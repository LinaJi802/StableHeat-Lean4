import checks.GaussianPairing
import checks.TwoProfiles

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

def conjugate (f : ℝ → ℝ) (x : ℝ) := exp (x^2/2)*f x

lemma conjugate_first {f : ℝ → ℝ} (h : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (conjugate f) (exp (x^2/2)*(x*f x + deriv f x)) x := by
  apply ((inverse_gaussian x).mul (h x).hasDerivAt).congr_deriv
  ring

lemma conjugate_second {f : ℝ → ℝ} (h : Differentiable ℝ f)
    (k : Differentiable ℝ (deriv f)) (x : ℝ) :
    HasDerivAt (deriv (conjugate f))
      (exp (x^2/2)*((x^2+1)*f x + 2*x*deriv f x + deriv (deriv f) x)) x := by
  have he : deriv (conjugate f) =
      fun y => exp (y^2/2)*(y*f y + deriv f y) :=
    funext fun y => (conjugate_first h y).deriv
  rw [he]
  have hv := ((hasDerivAt_id' x).mul (h x).hasDerivAt).add (k x).hasDerivAt
  apply ((inverse_gaussian x).mul hv).congr_deriv
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

theorem conjugate_killed {f : ℝ → ℝ} (h : Differentiable ℝ f)
    (k : Differentiable ℝ (deriv f)) (a x : ℝ) :
    killed a (conjugate f) x =
        exp (x^2/2) * (StableHeat.W a x*f x -
          (1/2)*(deriv (deriv f) x + x*deriv f x + f x)) := by
  rw [killed,generator,(conjugate_second h k x).deriv,(conjugate_first h x).deriv,conjugate]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.conjugate_first
#print axioms Manuscript.Details.conjugate_second
#print axioms Manuscript.Details.conjugate_killed

