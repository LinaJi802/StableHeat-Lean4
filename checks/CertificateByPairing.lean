import checks.TableByPairing
import checks.IndependentSpectrum
import checks.RayleighStability
import checks.DensityStatement

noncomputable section
namespace Manuscript
open Set StableHeat

theorem proposition214_by_pairing : Proposition214 := by
  have ha : (1.91668358684080516:ℝ) ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num
  have hb : (1.91668358684080517:ℝ) ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num
  rw [Proposition214,Projection.raw_lambda ha,Projection.raw_lambda hb]
  exact Enclosure.signs_by_pairing

theorem crossing_by_pairing : ∃! c, Crossing Lambda c := by
  obtain ⟨h₁,h₂,h₃,_⟩ := endpoints
  have hl : lower ∈ Ioo (1:ℝ) 2 := ⟨by linarith,h₂.trans h₃⟩
  have hu : upper ∈ Ioo (1:ℝ) 2 := ⟨by linarith,h₃⟩
  have he := proposition214_by_pairing
  rw [Proposition214,show (1.91668358684080516:ℝ) = lower by norm_num [lower],
    show (1.91668358684080517:ℝ) = upper by norm_num [upper],
    Projection.raw_lambda hl,Projection.raw_lambda hu] at he
  exact crossing_of_signs Projection.continuous_by_trial Projection.strict_by_trial he.1 he.2

theorem growth_range_by_pairing {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) :
    1 < p a ∧ p a < 10/9 := by
  obtain ⟨_,hc,_⟩ := crossing_by_pairing
  exact hc.growth_range ha hl

end Manuscript

#print axioms Manuscript.proposition214_by_pairing
#print axioms Manuscript.crossing_by_pairing
#print axioms Manuscript.growth_range_by_pairing
