import checks.BandLawProof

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

def normalizedQuantile (a u : ℝ) := (1-(1-(2:ℝ)^(-a))*u)^(-a)⁻¹

lemma normalized_base (ha : 0 < a) (hw : w ∈ Icc (0:ℝ) 1) :
    0 < 1 - (1-(2:ℝ)^(-a))*w := by
  have h := mul_le_of_le_one_right (width_pos ha).le hw.2
  change 0 < 1 - (1-left a)*w
  linarith [left_pos a]

lemma quantile_normalized (a J w) :
    quantile a J w / radius a J = normalizedQuantile a w :=
  mul_div_cancel_left₀ _ (radius_pos a J).ne'

lemma quantile_continuous (ha : 0 < a) :
    ContinuousOn (normalizedQuantile a) (Icc (0:ℝ) 1) := by
  intro w hw
  unfold normalizedQuantile
  exact ((continuousWithinAt_const.sub
    (continuousWithinAt_const.mul continuousWithinAt_id)).rpow_const
      (.inl (normalized_base ha hw).ne'))

lemma quantile_strict (ha : 0 < a) :
    StrictMonoOn (normalizedQuantile a) (Icc (0:ℝ) 1) := by
  intro u hu v hv h
  exact rpow_lt_rpow_of_neg (normalized_base ha hv)
    (sub_lt_sub_left (mul_lt_mul_of_pos_left h (width_pos ha)) 1)
    (by rw [inv_neg]; exact neg_neg_of_pos (inv_pos.mpr ha))

lemma quantile_order (ha : 0 < a) (J) :
    StrictMonoOn (quantile a J) (Icc (0:ℝ) 1) :=
  fun _ hu _ hv h => mul_lt_mul_of_pos_left (quantile_strict ha hu hv h) (radius_pos a J)

lemma rank_meas (a J) : Measurable (rank a J) := by
  unfold rank
  fun_prop

end Marks

end Manuscript

#print axioms Manuscript.Marks.normalized_base
#print axioms Manuscript.Marks.quantile_normalized
#print axioms Manuscript.Marks.quantile_continuous
#print axioms Manuscript.Marks.quantile_strict
#print axioms Manuscript.Marks.quantile_order
#print axioms Manuscript.Marks.rank_meas

