import checks.SlopeComparison

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

def rayValue (b x ι t : ℝ) := smoothAbs b (x+ι*t)
def raySlope (b x ι t : ℝ) := ι*nx (x+ι*t) b
def rayCurvature (b x ι t : ℝ) := b^2/N (x+ι*t) b^3

lemma on_ray (x t) (hι : |ι| = 1) : ι*(x+ι*t) = ι*x+t := by
  rw [mul_add,← mul_assoc,← pow_two,sign_sq hι,one_mul]

lemma ray_deriv (hb : 0 < b) (x ι t) : HasDerivAt (rayValue b x ι) (raySlope b x ι t) t := by
  refine ((smooth_x hb _).comp t (((hasDerivAt_id' t).const_mul ι).const_add x)).congr_deriv ?_
  rw [raySlope,mul_one,mul_comm]

lemma ray_second (hb : 0 < b) (hι : |ι| = 1) (x t) :
    HasDerivAt (raySlope b x ι) (rayCurvature b x ι t) t := by
  have hu := smooth_xx hb (x+ι*t)
  rw [show deriv (smoothAbs b) = fun z => nx z b from funext fun z => (smooth_x hb z).deriv] at hu
  refine (((hu.comp t (((hasDerivAt_id' t).const_mul ι).const_add x)).const_mul ι)).congr_deriv ?_
  rw [mul_one,← mul_rotate',← mul_assoc,← pow_two,sign_sq hι,one_mul]
  rfl

lemma ray_curvature_bound (hb : 0 < b) (hι : |ι| = 1) (x) (ht : 0 ≤ t) :
    0 ≤ rayCurvature b x ι t ∧ rayCurvature b x ι t ≤ 8*(b/rayK b x ι)^2/rayK b x ι := by
  have hh : rayK b x ι ≤ rayK b (x+ι*t) ι := by
    rw [rayK,rayK,on_ray _ _ hι]
    exact add_le_add le_rfl (max_le_max (le_add_of_nonneg_right ht) le_rfl)
  have hk := rayK_pos hb x ι
  have hp := N_pos (x+ι*t) hb
  rw [rayK_reach hι b (x+ι*t)] at hh
  have hu := pow_le_pow_left₀ hk.le (hh.trans (reach_le _ _ _)) 3
  rw [rayCurvature]
  refine ⟨by positivity,?_⟩
  rw [show 8*(b/rayK b x ι)^2/rayK b x ι = 8*b^2/rayK b x ι^3 by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg b)).trans_eq (by ring)

end Details

end Manuscript

#print axioms Manuscript.Details.ray_deriv
#print axioms Manuscript.Details.ray_second
#print axioms Manuscript.Details.ray_curvature_bound

