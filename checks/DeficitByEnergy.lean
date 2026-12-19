import checks.OptimalGaussian

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
lemma rescale_exponent (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    (massAt a t)^(-StableHeat.q a (Lambda a)) = exp (-decayRate a*t) := by
  rw [massAt,← exp_mul]
  congr 1
  unfold decayRate
  linear_combination -t*gamma_q (l := Lambda a) ha

lemma undo_strength (ha : a ∈ Ioo (1:ℝ) 2) {L : ℝ} (hL : 0 < L) :
    massAt a (log L / γ a) = L := by
  rw [massAt,div_mul_cancel₀ _ (gamma_pos ha).ne',exp_log hL]

theorem point_gap (ha : a ∈ Ioo (1:ℝ) 2) (hd : d < 1/2) :
    ∃ C > 0, ∀ L > 0, ∀ x, 0 ≤ StableHeat.F a x - pointV a L 1 x ∧
      StableHeat.F a x - pointV a L 1 x ≤ C * L ^ (-StableHeat.q a (Lambda a)) * exp (-d*x^2) := by
  obtain ⟨C,hC,h⟩ := gaussian_decay ha hd
  refine ⟨C,hC,fun L hL x => ?_⟩
  have hw := undo_strength ha hL
  rw [← hw,rescale_exponent ha]
  exact ⟨deficit_nonneg ha _ x,h _ x⟩

end Projection

end Manuscript

#print axioms Manuscript.Projection.rescale_exponent
#print axioms Manuscript.Projection.undo_strength
#print axioms Manuscript.Projection.point_gap

