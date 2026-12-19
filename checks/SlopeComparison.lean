import checks.RaySlope

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

lemma rayK_outward (hι : |ι| = 1) (hx : 0 ≤ ι*x) (b : ℝ) :
    rayK b x ι = b+|x| := by
  rw [rayK,max_eq_left hx,← sign_abs hι x,abs_of_nonneg hx]

theorem slope_bounds (hb : 0 < b) (hι : |ι| = 1) (x : ℝ) :
    1/2 * (b/rayK b x ι)^2 ≤ 1-ι*deriv (smoothAbs b) x ∧
    1-ι*deriv (smoothAbs b) x ≤ 4*(b/rayK b x ι)^2 := by
  rcases le_total (ι*x) 0 with hi|hi
  · obtain ⟨hl,hr⟩ := inward_slope hb hι hi
    rw [rayK,max_eq_right hi,add_zero,div_self hb.ne',one_pow]
    constructor <;> linarith only [hl,hr]
  have hp := N_pos x hb
  have hk := rayK_pos hb x ι
  have hh : rayK b x ι ≤ 2*N x b := by rw [rayK_reach hι]; exact reach_le _ _ _
  have hn : N x b ≤ rayK b x ι := by
    rw [rayK_outward hι hi]
    simpa only [abs_of_pos hb,add_comm] using N_le x b
  have he : N x b*(N x b+|x|) ≤ 2*(rayK b x ι)^2 := by
    have ht := abs_N₁ x b
    exact (mul_le_mul hn (show N x b + |x| ≤ 2*rayK b x ι by linarith) (by positivity)
      hk.le).trans_eq (by ring)
  have hf : rayK b x ι ^ 2 ≤ 4 * (N x b*(N x b+|x|)) := by
    nlinarith only [pow_le_pow_left₀ hk.le hh 2,mul_nonneg hp.le (abs_nonneg x)]
  rw [outward_formula hb hι hi,div_pow]
  constructor
  · rw [show 1/2*(b^2/rayK b x ι^2) = b^2/(2*rayK b x ι^2) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) he
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hf (sq_nonneg b)).trans_eq (by ring)

lemma total_increase (hb : 0 < b) (hι : |ι| = 1) (x : ℝ) :
    0 < 1-ι*nx x b ∧ 1-ι*nx x b ≤ 4*(b/rayK b x ι)^2 := by
  have hk := rayK_pos hb x ι
  rw [← (smooth_x hb x).deriv]
  exact ⟨lt_of_lt_of_le (by positivity) (slope_bounds hb hι x).1,(slope_bounds hb hι x).2⟩

end Details

end Manuscript

#print axioms Manuscript.Details.slope_bounds
#print axioms Manuscript.Details.total_increase

