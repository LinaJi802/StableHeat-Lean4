import StableHeat.Jump.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

def smoothAbs (b x : ℝ) := N x b - b

lemma smooth_formula (D A) : q.φ D A = smoothAbs (q.σ A) D := rfl

lemma sigma_deriv (hA : 0 ≤ A) : HasDerivAt q.σ (q.slope A) A := by
  refine (((hasDerivAt_id' A).const_mul q.δ).fun_div
    ((hasDerivAt_id' A).const_add q.B) (q.den hA).ne').congr_deriv ?_
  rw [Tune.slope]
  ring

lemma width_radius (hb : 0 < b) (x : ℝ) :
    N x b ^ 3 = (x^2+b^2)^(3/2:ℝ) := by
  rw [N,Real.sqrt_eq_rpow,← rpow_natCast,← rpow_mul (by positivity)]
  norm_num

lemma radius_x (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun z => N z b) (nx x b) x := by
  refine ((((hasDerivAt_id' x).pow 2).add_const (b^2)).sqrt (show x^2+b^2 ≠ 0 by positivity)).congr_deriv ?_
  simp only [nx,N,Pi.pow_apply]
  ring

lemma smooth_x (hb : 0 < b) (x : ℝ) :
    HasDerivAt (smoothAbs b) (nx x b) x :=
  (radius_x hb x).sub_const b

lemma smooth_xx (hb : 0 < b) (x : ℝ) :
    HasDerivAt (deriv (smoothAbs b)) (b^2/N x b^3) x := by
  have he : deriv (smoothAbs b) = fun z => nx z b :=
    funext fun z => (smooth_x hb z).deriv
  rw [he]
  have hp := N_pos x hb
  refine ((hasDerivAt_id' x).fun_div (radius_x hb x) hp.ne').congr_deriv ?_
  rw [nx]
  field_simp
  nlinarith only [N_sq x b]

lemma smooth_second (hb : 0 < b) (D) :
    deriv (deriv (smoothAbs b)) D = b^2/(D^2+b^2)^(3/2:ℝ) := by
  rw [(smooth_xx hb D).deriv,width_radius hb]

end Details

end Manuscript

#print axioms Manuscript.Details.smooth_formula
#print axioms Manuscript.Details.sigma_deriv
#print axioms Manuscript.Details.radius_x
#print axioms Manuscript.Details.smooth_x
#print axioms Manuscript.Details.smooth_xx
#print axioms Manuscript.Details.smooth_second

