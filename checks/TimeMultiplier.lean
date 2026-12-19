import checks.LogPotential

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

def factor (B r t : ℝ) := exp (B/r*t^(-r))
def lifted (B r : ℝ) (u : SpaceTime) (t x) := factor B r t * u t x

lemma factor_range (hB : 0 < B) (hr : 0 < r) (ht : 1 ≤ t) :
    factor B r t ∈ Icc 1 (exp (B/r)) := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨one_le_exp_iff.mpr (by positivity),exp_le_exp.mpr ?_⟩
  exact mul_le_of_le_one_right (by positivity)
    (rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr hr.le))

lemma factor_initial (B r) : factor B r 1 = exp (B/r) := by simp [factor]

lemma factor_derivative (hr : 0 < r) (ht : 0 < t) (B) :
    HasDerivAt (factor B r) (-(B*t^(-r-1)) * factor B r t) t := by
  apply ((((hasDerivAt_id' t).rpow_const (p := -r) (.inl ht.ne')).const_mul (B/r)).exp).congr_deriv
  unfold factor
  field_simp

def multiply (B : ℝ) (hr : 0 < r) (U : ClassicalHeat 1 u) :
    ClassicalHeat 1 (lifted B r u) where
  X t x := factor B r t * U.X t x
  XX t x := factor B r t * U.XX t x
  T t x := -(B*t^(-r-1)) * factor B r t * u t x + factor B r t * U.T t x
  cont := by
    intro z hz
    have hp := zero_lt_one.trans_le (show 1 ≤ z.1 from hz.1)
    exact (((factor_derivative hr hp B).continuousAt.comp continuousAt_fst).continuousWithinAt.mul
      (U.cont z hz))
  dx t ht x := (U.dx t ht x).const_mul _
  dxx t ht x := (U.dxx t ht x).const_mul _
  dt t ht x := (factor_derivative hr (zero_lt_one.trans ht) B).mul (U.dt t ht x)

lemma multiply_residual (B : ℝ) (hr : 0 < r) (U : ClassicalHeat 1 u) (t x) :
    (multiply B hr U).residual t x = factor B r t *
      (U.residual t x - B*t^(-r-1)*u t x) := by
  simp only [ClassicalHeat.residual,multiply]
  ring

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.factor
#print axioms Manuscript.LinearEstimate.lifted
#print axioms Manuscript.LinearEstimate.factor_range
#print axioms Manuscript.LinearEstimate.factor_initial
#print axioms Manuscript.LinearEstimate.factor_derivative
#print axioms Manuscript.LinearEstimate.multiply
#print axioms Manuscript.LinearEstimate.multiply_residual

