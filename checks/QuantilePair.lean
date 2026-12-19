import checks.RankInverse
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

lemma half_test (ha : 0 < a) (J : ℕ) (z : ℝ) :
    rank a J z < 1/2 ↔ mid a < chart a (radius a J) z := by
  rw [rank_eq,div_lt_iff₀ (width_pos ha),mid,half]
  constructor <;> intro <;> linarith

lemma half_rank (ha : 0 < a) (J : ℕ) (z : ℝ) :
    1-(1-left a)*firstHalf (rank a J z) = mid a + offset a (radius a J) z := by
  unfold firstHalf offset
  by_cases h : rank a J z < 1/2
  · rw [ite_eq_left h,ite_eq_right (not_le.mpr ((half_test ha J z).mp h)),rank_eq,mul_div_cancel₀ _ (width_pos ha).ne']
    ring
  rw [ite_eq_right h,ite_eq_left (le_of_not_gt (mt (half_test ha J z).mpr h)),rank_eq,
    mul_sub,mul_div_cancel₀ _ (width_pos ha).ne',mid,half]
  ring

theorem lo_eq (ha : 0 < a) (J : ℕ) (z : ℝ) : lo a J z = Selection.low a J z := by
  rw [lo,quantile_eq,half_rank ha]
  rfl

theorem hi_eq (ha : 0 < a) (J : ℕ) (z : ℝ) : hi a J z = Selection.high a J z := by
  have he : 1 - (1-left a)*(firstHalf (rank a J z)+1/2) =
      left a + offset a (radius a J) z := by
    rw [mul_add,← sub_sub,half_rank ha,mid,half]
    ring
  rw [hi,quantile_eq,he]
  rfl

theorem quantile_spec (ha : 0 < a) (J : ℕ) : QuantileSpec a J := by
  refine ⟨fun z hz => ?_,fun _ hw => inverse_right ha J hw⟩
  have he := inverse_left ha hz
  have hr := rank_mem ha hz
  refine ⟨hr,he,?_,?_,?_⟩
  · rw [firstHalf]
    split
    · exact ⟨hr.1,by assumption⟩
    · exact ⟨sub_nonneg.mpr (le_of_not_gt (by assumption)),by linarith [hr.2]⟩
  · rw [lo_eq ha,hi_eq ha]
    rw [band_eq ha] at hz
    exact sub_pos.mp ((mul_pos (Selection.Randomized.fullGap_pos ha)
      (radius_pos ..)).trans_le (Selection.Randomized.sizes ha hz).2.2)
  by_cases hb : rank a J z < 1/2
  · left; rwa [lo,firstHalf,ite_eq_left hb,eq_comm]
  right; rwa [hi,firstHalf,ite_eq_right hb,sub_add_cancel,eq_comm]

end Marks

end Manuscript

#print axioms Manuscript.Marks.lo_eq
#print axioms Manuscript.Marks.hi_eq
#print axioms Manuscript.Marks.quantile_spec

