import StableHeat.Spectral
import StableHeat.Heat.Deficit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a : ℝ}

lemma inverse_gaussian (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (t^2/2)) (x*exp (x^2/2)) x := by
  convert Shooting.dexp_quad (1/2) x using 1
  · funext z
    ring_nf
  · ring_nf

/-- Line 603, in derivative rather than pointwise ODE notation. -/
theorem profile_derivative (P : StableHeat.Profile a) (x : ℝ) :
    HasDerivAt (fun z => exp (z^2/2)*deriv P.F z)
      (2*exp (x^2/2)*P.F x*(P.F x ^ (a-1) - 1/(a-1))) x := by
  have e : deriv P.F = P.D := funext fun y => (P.dF y).deriv
  rw [e]
  apply ((inverse_gaussian x).mul (P.ode x)).congr_deriv
  simp only [P.pow_eq,StableHeat.Profile.w,p]
  ring

/-- Applies in particular to the actual infinite point-source limit. -/
theorem limit_derivative (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    HasDerivAt (fun z => exp (z^2/2)*deriv (StableHeat.F a) z)
      (2*exp (x^2/2)*StableHeat.F a x*(StableHeat.F a x^(a-1) - 1/(a-1))) x := by
  rw [F_eq ha]
  exact profile_derivative _ x

/-- Line 691 with two potentially distinct profiles. -/
theorem crossed (P Q : StableHeat.Profile a) (x : ℝ) :
    HasDerivAt (fun z => exp (z^2/2) *
       (deriv P.F z * Q.F z - P.F z * deriv Q.F z))
      (2 * exp (x^2/2) * P.F x * Q.F x * (P.F x ^ (a-1) - Q.F x ^ (a-1))) x := by
  have ep : deriv P.F = P.D := funext fun y => (P.dF y).deriv
  have eq : deriv Q.F = Q.D := funext fun y => (Q.dF y).deriv
  rw [ep,eq]
  apply ((inverse_gaussian x).mul
    (((P.ode x).mul (Q.dF x)).sub ((P.dF x).mul (Q.ode x)))).congr_deriv
  simp only [P.pow_eq,Q.pow_eq,StableHeat.Profile.w,Pi.mul_apply,Pi.sub_apply]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.limit_derivative
#print axioms Manuscript.Details.crossed

