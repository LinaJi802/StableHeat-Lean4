import checks.GaussianAverages
import StableHeat.Physical.Flow

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

open SPDE.Dynkin Geometric
variable {μ ν : SPDE.State} {z ℓ : ℝ}

lemma root_increment (ha : 0 < a) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ c > 0, root a s - root a t = c * (s-t) := by
  rcases lt_trichotomy s t with h|h|h
  · have h₁ : root a s < root a t := rpow_lt_rpow hs h (by positivity)
    refine ⟨(root a s-root a t)/(s-t),div_pos_of_neg_of_neg (sub_neg.mpr h₁)
      (sub_neg.mpr h),?_⟩
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne)]
  · exact ⟨1,one_pos,by simp [h]⟩
  have h₁ : root a t < root a s := rpow_lt_rpow ht h (by positivity)
  refine ⟨(root a s-root a t)/(s-t),div_pos (sub_pos.mpr h₁) (sub_pos.mpr h),?_⟩
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]

/-- At a positive mark, the signed increment of the heat averages is a
strictly positive multiple of the difference in the rescaled densities. -/
theorem mark_direction (ha : 0 < a) (hh : 0 < h) (hl : 0 < ℓ) (x z : ℝ)
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) :
    ∃ c > 0, Jump.minus a h x f g (x + √h*z) * ℓ =
      c * (Geometric.rescale a h x f z - Geometric.rescale a h x g z) := by
  obtain ⟨k,hk,he⟩ := root_increment ha (hf (x + √h*z)) (hg (x + √h*z))
  have hp := rpow_pos_of_pos hh (-γ a)
  have hK := Jump.heat_pos hh x (x + √h*z)
  refine ⟨heatTest h x (x + √h*z)*k*ℓ/h^(-γ a),by positivity,?_⟩
  simp only [Jump.minus,he,Geometric.rescale,← mul_sub]
  rw [← mul_assoc _ (h^(-γ a)),div_mul_cancel₀ _ hp.ne']
  ring

theorem discarded_mark (ha : 0 < a) (hh : 0 < h) (hl : 0 < ℓ) (x z : ℝ)
    (hf : Represents μ f) (hg : Represents ν g) :
    let d := M h x μ - M h x ν
    let j := Jump.minus a h x f g (x+√h*z) * ℓ
    (¬ Both.keep (Geometric.rescale a h x f) (Geometric.rescale a h x g) z) ↔
      (M h x μ + M h x ν)/2 ≤ |d| ∧ 0 < d*j := by
  obtain ⟨c,hc,he⟩ := mark_direction ha hh hl x z hf.nn hg.nn
  have hv := keep_locations hf hg a hh x z
  dsimp only at hv ⊢
  rw [hv,he,mul_left_comm _ c,not_or,not_lt,not_le,
    mul_pos_iff_of_pos_left hc]

end Details

end Manuscript

#print axioms Manuscript.Details.root_increment
#print axioms Manuscript.Details.mark_direction
#print axioms Manuscript.Details.discarded_mark

