import checks.TruncatedBackground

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

theorem smoothed_truncation (I : Input a L f) (hη : 0 < η) (R t x : ℝ) :
    dist (functionV a (smoothed L η f) t x)
      (functionV a (smoothed L η (cropped f R)) t x) ≤ P t (outside f R) x := by
  rw [Real.dist_eq]
  have h := (smoothed_data I.hL hη I.hf).distance
    (smoothed_data I.hL hη (cropped_data I.hf R)) I.ha t x
  have he : (fun y => |smoothed L η f y - smoothed L η (cropped f R) y|) = outside f R := by
    ext y
    simp only [smoothed,add_sub_add_left_eq_sub]
    have h₁ := congrFun (cropped_add f R) y
    have h₂ := (outside_data I.hf R).nn y
    rw [← h₁,add_sub_cancel_left,abs_of_nonneg h₂]
  rwa [he] at h

theorem mixed_truncation (I : Input a L f) (R : ℝ) (ht : 0 < t) (x) :
    dist (Y a L f t x) (Y a L (cropped f R) t x) ≤ P t (outside f R) x := by
  have h := (Input.mk I.ha I.hL (cropped_data I.hf R)).add_bounds
    (outside_data I.hf R) ht x
  rw [cropped_add] at h
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact h.2

theorem crop_point_limit (I : Input a L f) (ht : 0 < t) (x) :
    Tendsto (fun R => Y a L (cropped f R) t x) atTop (𝓝 (Y a L f t x)) ∧
    TendstoUniformlyOn (fun R η => functionV a (smoothed L η (cropped f R)) t x)
      (fun η => functionV a (smoothed L η f) t x) atTop (Ioi 0) := by
  rw [Metric.tendsto_nhds,Metric.tendstoUniformlyOn_iff]
  constructor <;> intro ε hε
  · filter_upwards [(outside_limit I.hf t x).eventually (gt_mem_nhds hε)] with R hR
    rw [dist_comm]
    exact (mixed_truncation I R ht x).trans_lt hR
  filter_upwards [(outside_limit I.hf t x).eventually (gt_mem_nhds hε)] with R hR
  exact fun _ hη => (smoothed_truncation I hη R t x).trans_lt hR

end Details

end Manuscript

#print axioms Manuscript.Details.smoothed_truncation
#print axioms Manuscript.Details.mixed_truncation
#print axioms Manuscript.Details.crop_point_limit

