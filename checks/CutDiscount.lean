import checks.MeckeBalance
import StableHeat.Cut.Branch

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


open Poisson

def discount (a d : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f x)^a - ψ a d (f x)

lemma bb_ψ (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) {f : ℝ → ℝ}
    (hf : BB f) (hn : ∀ x, 0 ≤ f x) : BB (fun x => ψ a d (f x)) := by
  obtain ⟨B,hB⟩ := (hf.pow (zero_lt_one.trans ha.1).le hn).bound
  have hm : Measurable (fun q : ℝ × ℝ => κ (f q.1 * max (q.2-d) 0)) := by
    have := hf.meas
    unfold κ
    fun_prop
  refine BB.of_nonneg (hm.stronglyMeasurable.integral_prod_right' (ν := nu a)).measurable
    (fun x => integral_nonneg fun _ => κ_nn _) (C := B) fun x => ?_
  exact (sub_nonneg.mp (ψ_bounds ha hd (hn x)).2.1).trans ((le_abs_self _).trans (hB x))

lemma mark_integral (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∫ z, exp (-(J a d u z * v)) - 1 ∂nu a) =
      u * (ψ a d v - kill a d * v) := by
  obtain ⟨hi,he⟩ := mean_real ha hd hu
  have hj : Integrable (fun z => exp (-(J a d u z * v)) - 1) (nu a) := by
    refine (hi.mul_const v).mono' (by unfold J; fun_prop) ?_
    filter_upwards with z
    have hz : 0 ≤ J a d u z * v := mul_nonneg (le_max_right _ _) hv
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hz)))]
    linarith only [add_one_le_exp (-(J a d u z * v))]
  have he' : (∫ z, (exp (-(J a d u z * v)) - 1) + J a d u z * v ∂nu a) =
      u * ψ a d v := by
    simp_rw [mul_comm (J a d u _) v]
    exact (branch ha hd hu hv).1
  rw [integral_add hj (hi.mul_const v),integral_mul_const,he] at he'
  linarith only [he']

def loss (a d : ℝ) (μ : State) (F : ℝ → ℝ → ℝ) (ω : World) (r : ℝ) :=
  value a d μ F ω r * eval (state a d μ r ω) (discount a d (F r))

theorem loss_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ω) {r : ℝ}
    (hf : BB (F r)) (hn : ∀ x, 0 ≤ F r x) {C : ℝ} (hC : ∀ x, F r x ≤ C) :
    0 ≤ loss a d μ F ω r ∧ loss a d μ F ω r ≤ mixed a d * C := by
  let ν := state a d μ r ω
  have hi := (hf.pow (zero_lt_one.trans ha.1).le hn).sub (bb_ψ ha hd hf hn)
  have hn' : 0 ≤ value a d μ F ω r := (exp_pos _).le
  have hk := (mixed_pos ha hd).le
  have hc := (hn 0).trans (hC 0)
  refine ⟨mul_nonneg hn' (eval_nn ν fun x => (ψ_bounds ha hd (hn x)).2.1),?_⟩
  have h : eval ν (discount a d (F r)) ≤ mixed a d * C * eval ν (F r) := by
    rw [← eval_scale]
    refine integral_mono hi.integrable (hf.scale _).integrable fun x => ?_
    refine (ψ_bounds ha hd (hn x)).2.2.trans ?_
    calc
      _ = mixed a d * F r x * F r x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC x) hk) (hn x)
  refine (mul_le_mul_of_nonneg_left h hn').trans ?_
  change exp (-eval ν (F r)) * _ ≤ _
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (eval ν (F r))])
    (mul_nonneg hk hc)

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.loss_bound
#print axioms StableHeat.Cut.Laplace.mark_integral

