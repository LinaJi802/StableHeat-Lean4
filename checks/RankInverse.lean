import checks.QuantileStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection (chart quant left mid half offset half_end left_pos radius_pos)
open Selection.Randomized (fullBand fullBand_eq)
variable {a w z : ℝ} {J : ℕ}

theorem width_pos (ha : 0 < a) : 0 < 1-left a := by
  have h := Selection.half_pos ha
  unfold half at h
  linarith

theorem band_eq (ha : 0 < a) (J : ℕ) : band a J = fullBand a J :=
  (fullBand_eq ha J).symm

theorem band_iff (ha : 0 < a) :
    z ∈ band a J ↔ 0 < z ∧ left a < chart a (radius a J) z ∧ chart a (radius a J) z ≤ 1 := by
  rw [band_eq ha]
  change _ ↔ 0 < z ∧ left a < chart a (Selection.radius a J) z ∧
    chart a (Selection.radius a J) z ≤ 1
  simp only [fullBand,Selection.window,mem_union,mem_ofPred_eq,mem_Ioc,half_end]
  have h₀ : left a < mid a := lt_add_of_pos_right _ (Selection.half_pos ha)
  have h₁ : mid a < 1 := by linarith [half_end a,Selection.half_pos ha]
  unfold mid at *
  grind

lemma rank_eq (a z : ℝ) (J : ℕ) :
    rank a J z = (1-chart a (radius a J) z)/(1-left a) := rfl

lemma quantile_eq (a w : ℝ) (J : ℕ) :
    quantile a J w = quant a (radius a J) (1 - (1-left a)*w) := rfl

lemma rank_mem (ha : 0 < a) (h : z ∈ band a J) : rank a J z ∈ Ico (0:ℝ) 1 := by
  obtain ⟨_,hl,hu⟩ := (band_iff ha).mp h
  rw [rank_eq]
  exact ⟨div_nonneg (sub_nonneg.mpr hu) (width_pos ha).le,
    (div_lt_iff₀ (width_pos ha)).mpr (by linarith)⟩

lemma inverse_left (ha : 0 < a) (h : z ∈ band a J) :
    quantile a J (rank a J z) = z := by
  rw [quantile_eq,rank_eq,mul_div_cancel₀ _ (width_pos ha).ne',sub_sub_cancel]
  exact Selection.quant_chart ha (radius_pos ..) ((band_iff ha).mp h).1

lemma inverse_right (ha : 0 < a) (J : ℕ) (hw : w ∈ Ico (0:ℝ) 1) :
    quantile a J w ∈ band a J ∧ rank a J (quantile a J w) = w := by
  have hl : left a < 1 - (1-left a)*w := by
    linarith [mul_lt_mul_of_pos_left hw.2 (width_pos ha)]
  have hu : 1 - (1-left a)*w ≤ 1 := sub_le_self _ (mul_nonneg (width_pos ha).le hw.1)
  have ht := (left_pos a).trans hl
  have hZ : 0 < radius a J := radius_pos ..
  rw [band_iff ha,rank_eq,quantile_eq,Selection.chart_quant ha hZ ht,sub_sub_cancel]
  exact ⟨⟨Selection.quant_pos _ hZ ht,hl,hu⟩,mul_div_cancel_left₀ _ (width_pos ha).ne'⟩

end Marks

end Manuscript

#print axioms Manuscript.Marks.band_iff
#print axioms Manuscript.Marks.inverse_left
#print axioms Manuscript.Marks.inverse_right

