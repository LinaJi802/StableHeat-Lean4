import checks.UniformBand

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

open Selection.Randomized (uniform)
theorem uniform_rank (ha : a ∈ Ioo (1:ℝ) 2) (J) :
    ((nu a).restrict (fullBand a J)).map (rank a J) =
      nu a (fullBand a J) • uniform := by
  have ha' := zero_lt_one.trans ha.1
  rw [← band_eq ha']
  have hm : nu a (band a J) < ∞ := (band_total ha J).trans_lt (band_law ha J).2.1
  let _ : IsFiniteMeasure ((nu a).restrict (band a J)) := ⟨by simpa using hm⟩
  apply Measure.ext_of_Iic
  intro w
  rw [Measure.map_apply (rank_meas ..) measurableSet_Iic,
    Measure.restrict_apply ((rank_meas ..) measurableSet_Iic),smul_apply,smul_eq_mul]
  rcases lt_or_ge w 0 with h|h
  · have he : rank a J ⁻¹' Iic w ∩ band a J = ∅ := eq_empty_of_forall_notMem
      fun _ h' => (h.trans_le (rank_mem ha' h'.2).1).not_ge h'.1
    have hf : Iic w ∩ Ioo (0:ℝ) 1 = ∅ := eq_empty_of_forall_notMem
      fun _ h' => (h.trans h'.2.1).not_ge h'.1
    rw [he,uniform,Measure.restrict_apply measurableSet_Iic,hf,measure_empty,measure_empty,mul_zero]
  rcases lt_or_ge w 1 with hu|hu
  · rw [rank_cdf_event ha' J ⟨h,hu⟩,band_total ha,uniform_cdf ⟨h,hu⟩]
    exact ((band_law ha J).2.2.2.2.1 w ⟨h,hu.le⟩).2
  have he : band a J ⊆ rank a J ⁻¹' Iic w :=
    fun _ hx => (rank_mem ha' hx).2.le.trans hu
  have hf : Ioo (0:ℝ) 1 ⊆ Iic w := fun _ hx => hx.2.le.trans hu
  rw [inter_eq_right.mpr he,uniform,Measure.restrict_apply measurableSet_Iic,
    inter_eq_right.mpr hf,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]

theorem rank_borel (ha : a ∈ Ioo (1:ℝ) 2) (J) {B : Set ℝ} (hB : MeasurableSet B) :
    (nu a).restrict (fullBand a J) (rank a J ⁻¹' B) =
      nu a (fullBand a J) * uniform B := by
  rw [← Measure.map_apply (rank_meas ..) hB,uniform_rank ha J,smul_apply,smul_eq_mul]

end Marks

end Manuscript

#print axioms Manuscript.Marks.uniform_rank
#print axioms Manuscript.Marks.rank_borel

