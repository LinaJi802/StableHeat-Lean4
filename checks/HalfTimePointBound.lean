import checks.MixedTruncation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}

lemma evolved_mixed_integrable (I : Input a L f) (hi : Integrable f) (ht : 0 < t) :
    Integrable (Y a L f t) := by
  refine ((point_integrable L ht).add (heat_in_L1 I.hf hi t)).mono'
    (I.bb ht).meas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (I.nn ht _)]
  exact I.le ht x

lemma evolved_smooth_integrable (I : Input a L f) (hi : Integrable f) (hη : 0 < η)
    (t : ℝ) : Integrable (functionV a (smoothed L η f) t) := by
  have h := smoothed_data I.hL hη I.hf
  refine (heat_in_L1 h ((point_integrable L hη).add hi) t).mono'
    (h.sol I.ha t).meas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg ((h.sol I.ha t).nn _)]
  exact h.le I.ha _ _

theorem half_time_distance (I : Input a L f) (hi : Integrable f)
    (hη : 0 < η) (ht : 0 < t) (x) :
    dist (functionV a (smoothed L η f) t x) (Y a L f t x) ≤
      Form.Z / √(t/2) *
        ∫ y, |functionV a (smoothed L η f) (t/2) y - Y a L f (t/2) y| := by
  have hs := half_pos ht
  have h := smoothed_data I.hL hη I.hf
  have hu := h.sol I.ha (t/2)
  have h₁ := l1_distance I.ha hu (I.evolved hs)
    ((evolved_smooth_integrable I hi hη (t/2)).sub (evolved_mixed_integrable I hi hs)).abs hs le_rfl x
  rw [Heat.flow I.ha (Free.of_function h.toBB h.nn) (h.mild I.ha) hs (hu.mild I.ha) hs,
    I.response hs hs,add_halves] at h₁
  exact h₁

end Details

end Manuscript

#print axioms Manuscript.Details.evolved_mixed_integrable
#print axioms Manuscript.Details.evolved_smooth_integrable
#print axioms Manuscript.Details.half_time_distance

