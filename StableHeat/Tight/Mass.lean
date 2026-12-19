import StableHeat.Tight.Exponential

/-! Uniform integrability of the mass at all deterministic times in a bounded interval. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

open Jump Poisson
variable {h ε C : ℝ} {F : ℝ → ℝ → ℝ}

variable {c : ℝ}

lemma eval_const (μ : State) (c) : eval μ (fun _ => c) = c * mass μ := by
  simpa using eval_scale μ c (fun _ => 1)

lemma mass_meas : Measurable mass := by
  simpa only [eval_one] using eval_meas_nn (φ := fun _ => 1) measurable_const (fun _ => zero_le_one)

lemma mass_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 ≤ t) :
    (∫ ω, mass (state a d μ t ω) ∂base a) = mass μ := by
  have hh := heat_mean ha hd μ ht (BB.const 1)
  rw [show P t (fun _ => 1) = fun _ => 1 from funext (P_const 1 t)] at hh
  simpa using hh

lemma mass_increment (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 ≤ t) (c) :
    ∀ᵐ ω ∂base a, centered a (reward a d μ 0 t (fun _ _ => c)) ω =
      c*mass (state a d μ t ω) - c*mass μ := by
  have hh := mild ha hd μ le_rfl ht (BB.const c)
  have he : backwards t (fun _ => c) = fun _ _ => c := by ext; simp [backwards]
  rw [he] at hh
  filter_upwards [hh,initial ha hd μ] with ω hw hy
  rw [← hw,increment,hy,show P (t-0) (fun _ => c) = fun _ => c from funext (P_const c _),
    eval_const,eval_const]

lemma mass_laplace (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 ≤ t) (hc : 0 ≤ c) :
    Budget (base a) (fun ω => κ (c * mass (state a d μ t ω)))
      (κ (c*mass μ) + t*(c^a * mass μ)) := by
  let F := reward a d μ 0 t (fun _ _ => c)
  have hb (r x : ℝ) : |(fun _ _ : ℝ => c) r x| ≤ c := (abs_of_nonneg hc).le
  have hm : Measurable (Function.uncurry fun _ _ : ℝ => c) := measurable_const
  have hi := reward_aware ha hd μ le_rfl ht hm hb
  have he := exp_aware hi (reward_known _ _ _ _ _ hm) le_rfl ht
    (reward_time _ _ _ _ _ _) (fun ω p => by
      unfold reward; split
      · exact mul_nonneg (size_nn _ _ _ _ _) hc
      · exact le_rfl)
  have hu := bounded_toll ha hd μ le_rfl ht hm hb
  rw [sub_zero] at hu
  have hv : Budget (base a) (fun ω => Poisson.action (intensity a) (F ω))
      (t*(c^a * mass μ)) :=
    ⟨ae_of_all _ fun _ => action_nn _ _,hu.int.integral_prod_left,
      (integral_prod _ hu.int).symm.trans_le hu.le⟩
  refine exp_control (measurable_const.mul (mass_meas.comp
    (mstate a d μ measurable_const measurable_id'))) (fun _ => mul_nonneg hc (mass_nn _))
    ((mass_moment ha hd μ ht).int.const_mul c) ?_ he hv ?_
  · rw [integral_const_mul,mass_mean ha hd μ ht]
  filter_upwards [mass_increment ha hd μ ht c] with ω hw
  dsimp only [F]
  rw [hw,← exp_add]
  congr 1
  ring

def tailCost (a T : ℝ) (μ : State) (c : ℝ) := c*(mass μ)^2 + T*(c^(a-1)*mass μ)
lemma tail_zero (ha : 1 < a) (T μ) : Tendsto (tailCost a T μ) (𝓝[>] 0) (𝓝 0) := by
  have hu : Continuous (tailCost a T μ) := by
    have := sub_pos.mpr ha
    unfold tailCost; fun_prop
  simpa [tailCost,zero_rpow (sub_pos.mpr ha).ne'] using hu.continuousWithinAt
    (x := 0) (s := Ioi 0) |>.tendsto

lemma excess_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 ≤ t) (hT : t ≤ T) (hc : 0 < c) :
    Budget (base a) (fun ω => max (mass (state a d μ t ω) - c⁻¹) 0) (tailCost a T μ c) := by
  have hb := (mass_laplace ha hd μ ht hc.le).scale (inv_pos.mpr hc).le
  refine (hb.bigger ?_).mono
    (((mass_meas.comp (mstate a d μ measurable_const measurable_id')).sub
      measurable_const).max measurable_const)
    (ae_of_all _ fun _ => le_max_right _ _) (ae_of_all _ fun ω => ?_)
  · have hm := mass_nn μ
    have hh := mul_nonneg hc.le hm
    refine (mul_le_mul_of_nonneg_left (add_le_add ((Jet.κ_cost hh).trans (Jet.cost_sq hh))
      (mul_le_mul_of_nonneg_right hT (mul_nonneg (rpow_nonneg hc.le a) hm)))
      (inv_pos.mpr hc).le).trans_eq ?_
    rw [tailCost,rpow_sub_one hc.ne']
    field_simp
  · dsimp only
    apply max_le _ (mul_nonneg (inv_pos.mpr hc).le (κ_nn _))
    rw [le_inv_mul_iff₀ hc,mul_sub,mul_inv_cancel₀ hc.ne',κ]
    linarith [exp_pos (-(c*mass (state a d μ t ω)))]

end StableHeat.Cut
