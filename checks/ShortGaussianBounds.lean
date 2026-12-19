import checks.NoiseExpansion

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
open Heat
variable {x t : ℝ}

lemma shrink_le (ht : 0 ≤ t) : shrink t ≤ 1 := exp_le_one_iff.mpr (by linarith)
lemma difference_le (ht : 0 ≤ t) : 1 - shrink t ≤ t := by
  unfold shrink
  linarith [add_one_le_exp (-t/2)]
lemma spread_le (t : ℝ) : spread t ≤ t := by
  rw [spread,shrink,sq,← exp_add,show -t/2 + -t/2 = -t by ring]
  linarith [add_one_le_exp (-t)]

lemma curvature_le {B : ℝ} (hb : ∀ x, |lap φ x| ≤ B) (t x : ℝ) :
    |curvature φ t x| ≤ B/2 := by
  rw [curvature,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := B/2) (ae_of_all _ fun r => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact (mul_le_mul_of_nonneg_left (P_bound hb _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
  simp [Measure.real]

lemma shrink_test_le (hp : Smooth φ) {B : ℝ} (hb : ∀ x, |deriv φ x| ≤ B)
    (ht : 0 ≤ t) (x : ℝ) :
    |φ (shrink t * x) - φ x| ≤ t * (B * |x|) := by
  have hB := (abs_nonneg _).trans (hb 0)
  have he : |φ (shrink t * x) - φ x| ≤ B * |shrink t * x - x| := by
    simp only [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hp.diff y).hasDerivAt.hasDerivWithinAt)
      (fun y _ => by rw [Real.norm_eq_abs];exact hb y) (mem_univ x) (mem_univ _)
  rw [← sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr (shrink_le ht)),neg_sub] at he
  exact he.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (difference_le ht) (abs_nonneg x)) hB).trans_eq (by ring))

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.shrink_le
#print axioms Manuscript.Sobolev.difference_le
#print axioms Manuscript.Sobolev.spread_le
#print axioms Manuscript.Sobolev.curvature_le
#print axioms Manuscript.Sobolev.shrink_test_le

