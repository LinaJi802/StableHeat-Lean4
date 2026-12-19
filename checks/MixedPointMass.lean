import checks.UniformPointSource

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

theorem mixed_dominant (I : Input a L f) (ht : 0 < t) (hη : 0 < η) (h : η ≤ t) (x) :
    functionV a (smoothed L η f) t x ≤ √2 * point L (2*t) x + P t f x := by
  have hs := (smoothed_data I.hL hη I.hf).le I.ha t x
  change functionV _ _ _ _ ≤ datum _ _ _ at hs
  rw [smoothed_free I.hL hη I.hf ht.le x] at hs
  exact hs.trans (add_le_add (point_dominant I.hL ht (le_add_of_nonneg_right hη.le)
    (by linarith) x) le_rfl)

theorem mixed_L1 (I : Input a L f) (hi : Integrable f) (ht : 0 < t) :
    Tendsto (fun η => ∫ x, |functionV a (smoothed L η f) t x - Y a L f t x|)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hb : Integrable (fun x => √2 * point L (2*t) x + P t f x) :=
    ((point_integrable L (show 0 < 2*t by positivity)).const_mul _).add
      (heat_in_L1 I.hf hi t)
  refine positive_L1_limit hb ?_ (I.evolved ht) ?_ (mixed_uniform I ht).tendsto_at
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
      with η hη h
    exact ⟨(smoothed_data I.hL hη I.hf).sol I.ha t,mixed_dominant I ht hη (le_of_lt h)⟩
  intro x
  exact (I.le ht x).trans (add_le_add (point_dominant I.hL ht le_rfl (by linarith) x) le_rfl)

theorem kernel_L1 (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) :
    Tendsto (fun η => ∫ x, |functionV a (point L η) t x - pointV a L t x|)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have e (η : ℝ) : smoothed L η Mix.zero = point L η :=
    funext fun x => add_zero _
  simpa only [e,Y_zero] using mixed_L1 (Input.mk ha hL data_zero) (integrable_zero _ _ _) ht

end Details

end Manuscript

#print axioms Manuscript.Details.mixed_dominant
#print axioms Manuscript.Details.mixed_L1
#print axioms Manuscript.Details.kernel_L1

