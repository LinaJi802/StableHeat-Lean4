import EndpointSpectrum1222

/-!
# The odd solution at eigenvalue one, stable_1222.tex lines 1435–1443

We use the sign for which the differentiated profile is nonnegative on
the positive half-line. Gaussian energy and comparison of the quotient
with a positive ground state give the strict upper bound at α = 2.
-/

noncomputable section
namespace StableHeat.Endpoint1222
open Set Real MeasureTheory Filter Topology

namespace Quadratic
variable (P : Quadratic)

lemma F0_le : P.F 0 ≤ 1 := by
  have hi := (P.ode 0).neg.tendsto_slope
  by_contra! h
  have he : -(2 * P.F 0 ^ (2:ℕ) - 2 * P.F 0 - 0 * P.D 0) < 0 := by
    rw [sq]
    linarith [mul_lt_mul_of_pos_right h (P.pos 0)]
  have incl : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun _ hy => ne_of_gt hy
  obtain ⟨x,hx,hs⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((hi.mono_left incl).eventually (gt_mem_nhds he))).exists
  rw [slope_def_field,Pi.neg_apply,Pi.neg_apply,P.flat,neg_zero,sub_zero,sub_zero] at hs
  exact hs.not_ge (div_nonneg (neg_nonneg.mpr (P.D_nonpos hx.le)) hx.le)

def oddG (x : ℝ) := x * P.conjF x - P.conjV x
def oddV (x : ℝ) := 2 * (1 - P.F x) * P.conjF x

lemma oddG_eq (x : ℝ) : P.oddG x = exp ((1/2)*x^2) * (-P.D x) := by
  unfold oddG conjF conjV flux
  ring

lemma D_odd : Function.Odd P.D := by
  intro x
  have h := (P.dF (-x)).comp x (hasDerivAt_id' x).neg
  have h' : HasDerivAt P.F (P.D (-x)*(-1)) x :=
    h.congr_of_eventuallyEq (.of_forall fun y => (P.even y).symm)
  linarith [(P.dF x).unique h']

lemma oddG_odd : Function.Odd P.oddG := by
  intro x
  rw [P.oddG_eq,P.oddG_eq,P.D_odd,neg_sq,neg_neg,mul_neg,neg_neg]

lemma oddG_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.oddG x := by
  rw [P.oddG_eq]
  exact mul_nonneg (exp_pos _).le (neg_nonneg.mpr (P.D_nonpos hx))

lemma oddV_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.oddV x := by
  have h := (P.falling self_mem_Ici hx hx).trans P.F0_le
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (P.conjF_pos x).le

lemma doddG (x : ℝ) : HasDerivAt P.oddG (P.oddV x) x := by
  refine (((hasDerivAt_id' x).mul (P.dconjF x)).sub (P.dconjV x)).congr_deriv ?_
  unfold oddV
  ring

lemma doddV (x : ℝ) :
    HasDerivAt P.oddV (x*P.oddV x + 2*(2*P.F x-1)*P.oddG x) x := by
  refine ((((P.dF x).const_sub 1).const_mul 2).mul (P.dconjF x)).congr_deriv ?_
  unfold oddV oddG conjF conjV flux
  ring

lemma odd_finite : IntegrableOn (energy P.oddG P.oddV) (Ici 0) := by
  obtain ⟨C,hC,h⟩ := P.conjF_bound
  apply energy_of_slow (C := 2*C)
    (fun x _ => (P.doddG x).continuousAt.continuousWithinAt)
    (fun x _ => (P.doddV x).continuousAt.continuousWithinAt)
  · intro x hx
    rw [abs_of_nonneg (P.oddG_nonneg hx),slow,oddG]
    have e : 0 ≤ P.conjV x := mul_nonneg (exp_pos _).le (P.flux_nonneg hx)
    have u : x ≤ 2*(1+x) := by linarith
    have d := mul_le_mul u (h x) (P.conjF_pos x).le (by positivity)
    linarith
  · intro x hx
    rw [abs_of_nonneg (P.oddV_nonneg hx),slow,oddV]
    have u : 2*(1-P.F x) ≤ 2*(1+x) := by linarith [P.pos x]
    have d := mul_le_mul u (h x) (P.conjF_pos x).le (by positivity)
    linarith

lemma oddG_nontrivial : ∃ x ≥ 0, 0 < P.oddG x := by
  by_contra! hn
  have hD (x) (hx : 0 ≤ x) : 0 ≤ P.D x := by
    have h := hn x hx
    rw [P.oddG_eq] at h
    exact neg_nonpos.mp (nonpos_of_mul_nonpos_right h (exp_pos _))
  obtain ⟨C,hC,h⟩ := P.above (3/8) (by norm_num) (by norm_num)
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop ((log C-log (P.F 0))/(3/8))))).exists
  have inc := inc_of_hasDeriv hx (f := P.F) (fun t _ => (P.dF t).continuousAt.continuousWithinAt)
    (fun t ht => ⟨_,P.dF t,hD t ht.1.le⟩)
  have hb := log_le_log (P.pos x) (h x)
  rw [log_mul hC.ne' (exp_pos _).ne',log_exp] at hb
  change (log C-log (P.F 0))/(3/8) < x^2 at hx'
  linarith [log_le_log (P.pos 0) inc]

end Quadratic

theorem lt_one : Λ₂ < 1 := by
  obtain ⟨G⟩ := ground_two
  obtain ⟨x,hx,hpos⟩ := quadratic.oddG_nontrivial
  have hz : quadratic.oddG 0 = 0 := by
    have h := quadratic.oddG_odd 0
    rw [neg_zero] at h
    linarith
  have ode : OdeOn (Ici 0) V₂ 1 quadratic.oddG quadratic.oddV :=
    ⟨fun t _ => (quadratic.doddG t).hasDerivWithinAt,
      fun t _ => (quadratic.doddV t).hasDerivWithinAt⟩
  by_contra! hn
  have h := G.toMode.ratio_le ode quadratic.odd_finite (fun _ ht =>
    mul_nonneg (quadratic.oddG_nonneg ht) (sub_nonneg.mpr hn)) hx
  rw [hz,zero_div] at h
  exact (div_pos hpos (G.toMode.pos x hx)).not_ge h

theorem range_two : Λ₂ ∈ Ioo (1/2:ℝ) 1 := ⟨half_lt,lt_one⟩

end StableHeat.Endpoint1222

#print axioms StableHeat.Endpoint1222.lt_one
#print axioms StableHeat.Endpoint1222.range_two
