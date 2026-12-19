import checks.ScalarCharge
import checks.JointConvexity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

lemma tangent_exact (hA : 0 ≤ A) (hj : 0 ≤ t) :
    q.σ A + deriv q.σ A*t - q.σ (A+t) = deriv q.σ A*t^2/(q.B+A+t) := by
  have he := q.tangent hA (add_nonneg hA hj)
  rw [(sigma_deriv q hA).deriv]
  rwa [add_sub_cancel_left,← add_assoc q.B A t] at he

theorem tangent_error (D : ℝ) (hA : 0 ≤ A) (hj : 0 ≤ t) :
    let d := smoothAbs (q.σ (A+t)) D - smoothAbs (q.σ A+deriv q.σ A*t) D
    0 ≤ d ∧ d ≤ deriv q.σ A*t^2/(q.B+A+t) ∧
      d ≤ deriv q.σ A * cost (q.B+A) t := by
  have he := tangent_exact q hA hj
  have h₁ : q.σ (A+t) ≤ q.σ A+deriv q.σ A*t := by
    apply sub_nonneg.mp
    rw [he,(sigma_deriv q hA).deriv]
    exact div_nonneg (mul_nonneg (q.slope_pos hA).le (sq_nonneg _))
      (add_nonneg (q.den hA).le hj)
  have hu := width_order D (q.σ_nn (add_nonneg hA hj)) h₁
  refine ⟨sub_nonneg.mpr hu.1,hu.2.trans_eq he,hu.2.trans ?_⟩
  rw [(sigma_deriv q hA).deriv]
  exact q.tangent_jump hA hj

end Details

end Manuscript

#print axioms Manuscript.Details.tangent_exact
#print axioms Manuscript.Details.tangent_error

