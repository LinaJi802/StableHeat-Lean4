import checks.SplitQuotient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE
variable {b L r : ℝ}

/-- The exact window in lines 967–971, including both boundaries and the complement. -/
theorem window_indicator (hb : 0 < b) (hL : 0 ≤ L) (hle : L*b ≤ 1/2) (hr : 0 ≤ r) :
    exp (-(L*r)) - exp (-(r/b)) = exp (-(L*r))*(1-exp (-((b⁻¹-L)*r))) ∧
    exp (-(1/2))*(1-exp (-(1/4))) * (Ioc (b/2) b).indicator (fun _ => (1:ℝ)) r ≤
      exp (-(L*r)) - exp (-(r/b)) := by
  rw [div_eq_inv_mul]
  constructor
  · rw [mul_sub,mul_one,← exp_add,show -(L*r) + -((b⁻¹-L)*r) = -(b⁻¹*r) by ring]
  by_cases h : r ∈ Ioc (b/2) b
  · rw [indicator_of_mem h,mul_one]
    exact window_lower hb hL hle h
  rw [indicator_of_notMem h,mul_zero]
  exact sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (coeff_le hb hle) hr)))

end Details

end Manuscript

#print axioms Manuscript.Details.window_indicator

