import checks.FarLocations
import checks.NormalizedLevy
import checks.ComparisonCosts

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}
open SPDE.Dynkin

theorem far_lower (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hb : 0 < b)
    (he : 0 < ε) (hl : ε ≤ 1) :
    ∃ c > 0, ∀ f g, Slice f → Slice g → b ≤ minor f g → bothF a f g ≤ b⁻¹ →
      ENNReal.ofReal (c * ∫ z, far a ε f g z) ≤ H E f g := by
  obtain ⟨C,hC,h⟩ := separated_levy ha he hl
  have hp := mul_pos (exp_pos (-(b⁻¹)/2)) (mul_pos (lowerG_pos E) hb)
  have hq := mul_pos (rpow_pos_of_pos (lowerF_pos ha) a) hC
  refine ⟨_,mul_pos hp hq,fun f g hf hg hm hu => ?_⟩
  obtain ⟨hf',hg',hw⟩ := positive_pairings E hf hg hb hm hu
  rw [H_formula E hf' hg',mul_assoc,ENNReal.ofReal_mul hp.le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hw) (square_lower_direct ha E hC.le h hf hg hf' hg')

theorem strict_lower (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hb : 0 < b)
    (he : 0 < ε) (hl : ε ≤ 1) :
    ∃ c > 0, ∀ f g, Slice f → Slice g → b ≤ minor f g → bothF a f g ≤ b⁻¹ →
      ENNReal.ofReal (c * ∫ z in {z | |f z-g z| > ε*(f z+g z)},
        K 1 z^a*(f z+g z)) ≤ H E f g := by
  obtain ⟨C,hC,h⟩ := far_lower ha E hb he hl
  refine ⟨C,hC,fun f g hf hg hm hu => ?_⟩
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (strict_locations ha.1 hf hg ε) hC.le)).trans (h f g hf hg hm hu)

end Details

end Manuscript

#print axioms Manuscript.Details.far_lower
#print axioms Manuscript.Details.strict_lower
