import checks.FreeHeatDerivative

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
/-- A comparison polynomial at the right of time s and near space point x. -/
def barrier (s x B c t y : ℝ) := (t-s)*(B*((y-x)^2+(t-s))-c)

def polynomial (s x B c : ℝ) : ClassicalHeat s (barrier s x B c) where
  X t y := (t-s)*B*(2*(y-x))
  XX t _ := (t-s)*B*2
  T t y := B*((y-x)^2+2*(t-s))-c
  cont := (show Continuous (uncurry (barrier s x B c)) from by
    unfold barrier uncurry;fun_prop).continuousOn
  dx t _ y := by
    apply (((((hasDerivAt_id' y).sub_const x).pow 2).add_const (t-s) |>.const_mul B
      |>.sub_const c).const_mul (t-s)).congr_deriv
    ring
  dxx t _ y := by
    apply ((((hasDerivAt_id' y).sub_const x).const_mul 2).const_mul ((t-s)*B)).congr_deriv
    ring
  dt t _ y := by
    have h := (hasDerivAt_id' t).sub_const s
    apply (h.mul ((((h.const_add ((y-x)^2))).const_mul B).sub_const c)).congr_deriv
    ring

lemma polynomial_residual (s x B c t y : ℝ) :
    (polynomial s x B c).residual t y = B*((y-x)^2+(t-s))-c := by
  simp only [ClassicalHeat.residual,polynomial]
  ring

lemma polynomial_bound (hst : s ≤ t) (ht : t ≤ T) (hB : 0 ≤ B) (y) :
    -((T-s)*|c|) ≤ barrier s x B c t y := by
  have hn := sub_nonneg.mpr hst
  rw [barrier,← mul_neg]
  calc
    (T-s)* -|c| ≤ (t-s)* -|c| :=
      mul_le_mul_of_nonpos_right (sub_le_sub_right ht _) (neg_nonpos.mpr (abs_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      linarith only [le_abs_self c,mul_nonneg hB (add_nonneg (sq_nonneg (y-x)) hn)]) hn

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.barrier
#print axioms Manuscript.LinearEstimate.polynomial
#print axioms Manuscript.LinearEstimate.polynomial_residual
#print axioms Manuscript.LinearEstimate.polynomial_bound

