import checks.ContactQuadratic

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
lemma outside (hR : 0 < R) (hst : s ≤ t)
    (he : R ≤ dist (t,y) (s,x)) : min R (R^2) ≤ (y-x)^2+(t-s) := by
  simp only [Prod.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)] at he
  rcases le_max_iff.mp he with h|h
  · exact (min_le_left _ _).trans (h.trans (le_add_of_nonneg_left (sq_nonneg _)))
  have h' := pow_le_pow_left₀ hR.le h 2
  rw [sq_abs] at h'
  exact (min_le_right _ _).trans (h'.trans (le_add_of_nonneg_right (sub_nonneg.mpr hst)))

lemma local_minorant (hk : ContinuousWithinAt (uncurry k) (Ici s ×ˢ univ) (s,x))
    (hn : ∀ t ≥ s, ∀ y, 0 ≤ k t y) (hc : c < k s x) :
    ∃ B ≥ (0:ℝ), ∀ t ≥ s, ∀ y, c ≤ k t y + B*((y-x)^2+(t-s)) := by
  obtain ⟨R,hR,h⟩ := Metric.continuousWithinAt_iff.mp hk _ (sub_pos.mpr hc)
  let B := |c| / min R (R^2)
  have hp : 0 < min R (R^2) := lt_min hR (by positivity)
  have hB : 0 ≤ B := div_nonneg (abs_nonneg _) hp.le
  refine ⟨B,hB,fun t ht y => ?_⟩
  rcases lt_or_ge (dist (t,y) (s,x)) R with he|he
  · have hl := h (x := (t,y)) ⟨ht,mem_univ _⟩ he
    rw [Real.dist_eq,abs_lt] at hl
    have hj : c ≤ k t y := by
      simp only [uncurry_apply_pair] at hl
      linarith only [hl.1]
    exact hj.trans (le_add_of_nonneg_right
      (mul_nonneg hB (add_nonneg (sq_nonneg _) (sub_nonneg.mpr ht))))
  have hl := mul_le_mul_of_nonneg_left (outside hR ht he) hB
  rw [show B*min R (R^2) = |c| by unfold B; rw [div_mul_cancel₀ _ hp.ne']] at hl
  exact ((le_abs_self _).trans hl).trans (le_add_of_nonneg_left (hn _ ht _))

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.outside
#print axioms Manuscript.LinearEstimate.local_minorant

