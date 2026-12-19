import checks.HeatCurve

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Smoothing

variable {a : ℝ}

/-- U_ℓ and D_ℓ in the logarithmic time coordinates. -/
def stepU (a l : ℝ) := pointV a (exp (l*γ a)) 1
def deficit (a l x : ℝ) := StableHeat.F a x - stepU a l x

lemma step_rep (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    stepU a l x = exp (l*p a)*pointV a 1 (exp l) (exp (l/2)*x) := by
  have h := sqrt_pos_of_pos (exp_pos l)
  rw [point_scaling ha zero_le_one (exp_pos l), one_mul,exp_half,mul_div_cancel_left₀ _ h.ne',
    ← exp_mul,← exp_mul,mul_neg,exp_neg,← mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',one_mul,
    exp_mul l (γ a),stepU,exp_mul l (γ a)]

lemma step_dx (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    HasDerivAt (stepU a l) (exp (l*p a)*
      (deriv (pointV a 1 (exp l)) (exp (l/2)*x)*exp (l/2))) x := by
  have h := Free.of_point (L := 1) zero_le_one
  have hp := mild_classical ha h (V_mild ha h)
  have hx : DifferentiableAt ℝ (pointV a 1 (exp l)) (exp (l/2)*x) :=
    hp.dx _ (exp_pos _) _
  rw [show stepU a l = fun y => exp (l*p a)*pointV a 1 (exp l) (exp (l/2)*y)
    from funext (step_rep ha l)]
  simpa only [mul_one,comp_apply] using!
    ((hx.hasDerivAt.comp x ((hasDerivAt_id' x).const_mul (exp (l/2)))).const_mul (exp (l*p a)))

lemma step_dxx (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    HasDerivAt (deriv (stepU a l)) (exp (l*p a)*exp l*
      deriv (deriv (pointV a 1 (exp l))) (exp (l/2)*x)) x := by
  have h := Free.of_point (L := 1) zero_le_one
  have hp := mild_classical ha h (V_mild ha h)
  have hx : DifferentiableAt ℝ (deriv (pointV a 1 (exp l))) (exp (l/2)*x) :=
    hp.dxx _ (exp_pos _) _
  rw [show deriv (stepU a l) = fun y => exp (l*p a)*
    (deriv (pointV a 1 (exp l)) (exp (l/2)*y)*exp (l/2))
      from funext fun y => (step_dx ha l y).deriv]
  apply ((((hx.hasDerivAt.comp x ((hasDerivAt_id' x).const_mul (exp (l/2)))).mul_const
    (exp (l/2))).const_mul (exp (l*p a)))).congr_deriv
  have he : exp (l/2)*exp (l/2) = exp l := by rw [← exp_add,add_halves]
  linear_combination exp (l*p a)*deriv (deriv (pointV a 1 (exp l))) (exp (l/2)*x)*he

end Details

end Manuscript

#print axioms Manuscript.Details.step_rep
#print axioms Manuscript.Details.step_dx
#print axioms Manuscript.Details.step_dxx

