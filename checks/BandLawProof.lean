import checks.BandLawStatement
import checks.BandDistribution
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

lemma rank_two (ha : 0 < a) (J : ℕ) : rank a J (2*radius a J) = 1 := by
  have hZ : 0 < radius a J := radius_pos ..
  rw [rank_eq,chart,mul_div_cancel_right₀ _ hZ.ne']
  exact div_self (width_pos ha).ne'

lemma quantile_one (ha : 0 < a) (J : ℕ) : quantile a J 1 = 2*radius a J := by
  rw [quantile_eq,mul_one,sub_sub_cancel,quant,left,
    rpow_rpow_inv two_pos.le (neg_ne_zero.mpr ha.ne'),mul_comm]

lemma band_measure (ha : a ∈ Ioo (1:ℝ) 2) (J : ℕ) :
    levy a (Icc (radius a J) (2*radius a J)) =
      ENNReal.ofReal (Selection.factor a (radius a J))*ENNReal.ofReal (1-left a) := by
  have hZ : 0 < radius a J := radius_pos ..
  rw [levy_segment ha hZ (mul_pos two_pos hZ),chart,mul_div_cancel_right₀ _ hZ.ne']
  rfl

lemma band_cdf (ha : a ∈ Ioo (1:ℝ) 2) (hz : radius a J ≤ z) :
    levy a (Icc (radius a J) z) =
      levy a (Icc (radius a J) (2*radius a J)) * ENNReal.ofReal (rank a J z) := by
  have hZ : 0 < radius a J := radius_pos ..
  have hw := width_pos (zero_lt_one.trans ha.1)
  rw [band_measure ha,levy_segment ha hZ (hZ.trans_le hz),mul_assoc,rank_eq,
    ← ENNReal.ofReal_mul hw.le,mul_div_cancel₀ _ hw.ne']

theorem band_law (ha : a ∈ Ioo (1:ℝ) 2) (J : ℕ) : BandLaw a J := by
  have hp := zero_lt_one.trans ha.1
  have hZ : 0 < radius a J := radius_pos ..
  have hh := mul_pos two_pos hZ
  have hw := width_pos hp
  refine ⟨?_,?_,?_,fun _ hz => band_cdf ha hz.1,?_,quantile_spec hp J⟩
  · rw [band_measure ha]
    rw [← ENNReal.ofReal_mul (Selection.factor_pos ha hZ).le]
    exact ENNReal.ofReal_pos.mpr (mul_pos (Selection.factor_pos ha hZ) hw)
  · rw [band_measure ha]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [← Icc_self,levy_segment ha hh hh,chart,div_self hh.ne',one_rpow,sub_self,
      ENNReal.ofReal_zero,mul_zero]
  intro w hw
  rcases hw.2.eq_or_lt with he|ht
  · rw [he,quantile_one hp,ENNReal.ofReal_one,mul_one]
    exact ⟨⟨by linarith,le_rfl⟩,rfl⟩
  obtain ⟨h₁,h₂⟩ := inverse_right hp J (show w ∈ Ico (0:ℝ) 1 from ⟨hw.1,ht⟩)
  exact ⟨⟨h₁.1,h₁.2.le⟩,(band_cdf ha h₁.1).trans (by rw [h₂])⟩

end Marks

end Manuscript

#print axioms Manuscript.Marks.rank_two
#print axioms Manuscript.Marks.quantile_one
#print axioms Manuscript.Marks.band_measure
#print axioms Manuscript.Marks.band_cdf
#print axioms Manuscript.Marks.band_law

