import checks.RestartComparison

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

theorem strip_error (I : Input a L f) (hT : 0 < T) :
    ∃ c B : ℝ, ∀ d ∈ Ioo (0:ℝ) T, ∀ η > 0, ∀ t ≥ T, ∀ x : ℝ,
      dist (functionV a (smoothed L η f) t x) (Y a L f t x) ≤
        2 * (E c d-1) * B + Form.Z / √(T-d) * ∫ y, |point L (d+η) y - point L d y| := by
  obtain ⟨A,_,hA,ha,ha'⟩ := common_envelope I
  obtain ⟨c,hc⟩ := exists_cap I.ha hA
  let B := L * (Form.Z / √T) + A
  refine ⟨c,B,fun d hd η hη t ht x => ?_⟩
  have hg : 0 ≤ E c d-1 :=
    sub_nonneg.mpr (by rw [← E_zero c]; exact E_mono hc.pos hd.1.le)
  have hu := smoothed_data I.hL hη I.hf
  have hQ := Free.of_function hu.toBB hu.nn
  have hb : point L t 0 + A ≤ B := add_le_add (point_est I.hL hT ht _) le_rfl
  have h₁ := (restart_error (dominated_cap hc hQ (ha' η hη)) (hu.mild I.ha)
    hd.1 (hd.2.trans_le ht) x).trans
      (mul_le_mul_of_nonneg_left ((ha' η hη _ (hT.trans_le ht) x).trans hb) hg)
  have h₂ := (restart_error (dominated_cap hc I.raw ha) I.mild
    hd.1 (hd.2.trans_le ht) x).trans
      (mul_le_mul_of_nonneg_left ((ha _ (hT.trans_le ht) x).trans hb) hg)
  rw [dist_comm] at h₁
  have h₃ := raw_distance I hη hd.1 hd.2 ht x
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add h₁ h₃) h₂).trans_eq (by ring))

end Details

end Manuscript

#print axioms Manuscript.Details.strip_error

