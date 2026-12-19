import checks.CutLawStatement
import StableHeat.Randomized.Box

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat Selection
def recordedBand (j : ℕ) (a : ℝ) : Set Mark := {p | Randomized.eligible a j p}

lemma recordedBand_meas (j a) : MeasurableSet (recordedBand j a) :=
  Randomized.meligible a j measurable_id'

lemma recordedBand_intensity {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (j) :
    intensity a (recordedBand j a) =
      ENNReal.ofReal (factor a (radius a j) * (half a + half a) * (1/2)) := by
  have he := Randomized.eligible_mass a j
  rw [Randomized.band_mass ha,← ENNReal.ofReal_mul' (by norm_num : (0:ℝ) ≤ 1/2)] at he
  exact he

lemma recordedBand_positive {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (j) :
    0 < intensity a (recordedBand j a) ∧ intensity a (recordedBand j a) < ∞ := by
  rw [recordedBand_intensity ha j]
  have h₁ := factor_pos ha (radius_pos a j)
  have h₂ := Selection.half_pos (zero_lt_one.trans ha.1)
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity),ENNReal.ofReal_lt_top⟩

end Manuscript

#print axioms Manuscript.recordedBand_meas
#print axioms Manuscript.recordedBand_intensity
#print axioms Manuscript.recordedBand_positive

