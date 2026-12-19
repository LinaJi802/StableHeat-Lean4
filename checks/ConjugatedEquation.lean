import checks.LogParabolic
import checks.ConjugateGenerator

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

/-- The generator at lines 639–643 acts on the actual transformed deficit. -/
theorem transformed_equation {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    HasDerivAt (fun v => conjugate (deficit a v) x)
      ((1/(a-1)-1/2) * conjugate (deficit a l) x -
        killed a (conjugate (deficit a l)) x +
        remainder a l x * conjugate (deficit a l) x) l := by
  have h : Differentiable ℝ (deficit a l) := fun y =>
    (deficit_x ha l y).differentiableAt
  have k : Differentiable ℝ (deriv (deficit a l)) := fun y =>
    (deficit_xx ha l y).differentiableAt
  rw [conjugate_killed h k]
  apply ((deficit_time ha l x).const_mul (exp (x^2/2))).congr_deriv
  unfold conjugate p
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.transformed_equation

