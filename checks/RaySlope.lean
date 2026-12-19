import checks.ConvexApproximation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

def rayK (b x ι : ℝ) := b + max (ι*x) 0

lemma sign_abs (hι : |ι| = 1) (x) : |ι*x| = |x| := by rw [abs_mul,hι,one_mul]

lemma sign_sq (hι : |ι| = 1) : ι^2 = 1 := by rw [← sq_abs,hι,one_pow]

lemma rayK_pos (hb : 0 < b) (x ι) : 0 < rayK b x ι :=
  add_pos_of_pos_of_nonneg hb (le_max_right _ _)

lemma rayK_reach (hι : |ι| = 1) (b x) : rayK b x ι = reach x b ι := by
  rw [reach,rayK,mul_comm x]
  split
  next h => rw [max_eq_left h.le,← sign_abs hι x,abs_of_pos h]
  next h => rw [max_eq_right (le_of_not_gt h)]

lemma slope_value (hb : 0 < b) (x ι : ℝ) :
    1-ι*deriv (smoothAbs b) x = 1-ι*x/N x b := by
  rw [(smooth_x hb x).deriv,nx,mul_div_assoc]

lemma outward_formula (hb : 0 < b) (hι : |ι| = 1) (hx : 0 ≤ ι*x) :
    1-ι*deriv (smoothAbs b) x = b^2/(N x b*(N x b+|x|)) := by
  have hp := N_pos x hb
  have hu : ι*x = |x| := (abs_of_nonneg hx).symm.trans (sign_abs hι _)
  have ht : 0 < N x b + |x| := by positivity
  rw [slope_value hb,hu]
  field_simp
  nlinarith only [N_sq x b,sq_abs x]

lemma inward_slope (hb : 0 < b) (hι : |ι| = 1) (hx : ι*x ≤ 0) :
    1 ≤ 1-ι*deriv (smoothAbs b) x ∧ 1-ι*deriv (smoothAbs b) x ≤ 2 := by
  have hh : |ι*nx x b| ≤ 1 := by rw [sign_abs hι]; exact nx_le _ _
  constructor
  · rw [slope_value hb]
    linarith only [div_nonpos_of_nonpos_of_nonneg hx (N_nn x b)]
  rw [(smooth_x hb x).deriv]
  linarith [(abs_le.mp hh).1]

end Details

end Manuscript

#print axioms Manuscript.Details.rayK_reach
#print axioms Manuscript.Details.slope_value
#print axioms Manuscript.Details.outward_formula
#print axioms Manuscript.Details.inward_slope

