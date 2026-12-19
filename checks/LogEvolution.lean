import checks.LogCoordinates

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Smoothing

variable {a : ℝ}

lemma step_pow (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    stepU a l x ^ a = exp (l*p a)*exp l *
      (pointV a 1 (exp l) (exp (l/2)*x)) ^ a := by
  have h : ∀ y, 0 ≤ pointV a 1 (exp l) y := (V_mild ha (Free.of_point (L := 1) zero_le_one)).nn (exp l) (exp_pos l)
  rw [step_rep ha, mul_rpow (exp_pos _).le (h _),← exp_mul,← exp_add,
    show l*p a*a = l*p a+l by linear_combination l*p_mul ha.1]

/-- Lines 633–635. The change of variable is derived from the original mild
point-source solution. All derivatives in this statement are actual derivatives. -/
theorem step_evolution (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    HasDerivAt (fun r => stepU a r x)
      (1/2*(deriv (deriv (stepU a l)) x + x*deriv (stepU a l) x) +
        (1/(a-1))*stepU a l x - stepU a l x ^ a) l := by
  have h := Free.of_point (L := 1) zero_le_one
  have hu : Mild a (point 1) (pointV a 1) := V_mild ha h
  have hp := mild_classical ha h hu
  have ht : HasDerivAt exp (exp l) l := Real.hasDerivAt_exp _
  have hy : HasDerivAt (fun r : ℝ => exp (r/2)*x) (exp (l/2)*(1/2)*x) l :=
    ((hasDerivAt_id' l).div_const 2).exp.mul_const _
  have hc := curve_rule (u:=pointV a 1) ht hy (hp.dt _ (exp_pos l) _)
    (fun r y => hp.dx _ (exp_pos r) y) (gradient_mild ha h hu (exp_pos l) _)
  have hm := (((hasDerivAt_id' l).mul_const (p a)).exp).mul hc
  rw [show (fun r => stepU a r x) =
    (fun r => exp (r*p a)) * (fun r => pointV a 1 (exp r) (exp (r/2)*x))
    from funext fun r => step_rep ha r x]
  apply hm.congr_deriv
  rw [step_pow ha,step_rep ha,(step_dx ha l x).deriv,(step_dxx ha l x).deriv]
  simp only [SPDE.lap,reaction,p]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.step_pow
#print axioms Manuscript.Details.step_evolution

