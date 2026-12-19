import checks.LargeRemainder
import checks.SmallDifference
import checks.DirectedIncrement
import StableHeat.High.Point

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma large_coefficient (ha : a ∈ Ioo (1:ℝ) 2) (hA : q.B ≤ A)
    (D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : 8*reach D (q.σ A) (u-v) < |u-v|) :
    coeff a u v*(q.σ A/reach D (q.σ A) (u-v))^(1+a) ≤ 4*q.rem D A (u-v) (u+v) := by
  have hb := q.σ_pos (q.B_pos.trans_le hA)
  have hk := reach_pos D hb (u-v)
  have he := rpow_le_rpow_of_exponent_ge (div_pos hb hk)
    ((div_le_one hk).mpr (reach_ge _ _ _)) (by linarith [ha.1] : 2 ≤ 1+a)
  rw [rpow_two] at he
  have hn := abs_pos.mp (lt_trans (by positivity) hz)
  have hr := large_remainder q (D:=D) hA (orientation_unit (u-v))
    (orientation_value (u-v)) (add_nonneg hu hv)
    (by rwa [orientation_right hn])
  dsimp only at hr
  rw [orientation_right hn] at hr
  refine (mul_le_mul (coefficient_one ha.1 hu hv |>.trans (min_le_left _ _))
    he (rpow_nonneg (div_pos hb hk).le _) (abs_nonneg _)).trans ?_
  linarith only [hr.1.trans hr.2]

/-- Equation (2.32) with a constant independent of the aspect ratio. -/
theorem high_by_slope (ha : a ∈ Ioo (1:ℝ) 2) (hA : q.B ≤ A) (x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    coeff a u v * q.multiplier a x A (u-v) ≤
      128*q.δ^(1-a)*(q.rem x A (u-v) (u+v) + dust a q.δ (u+v)) := by
  have hp := q.B_pos.trans_le hA
  have hb := q.σ_pos hp
  have hk := reach_pos x hb (u-v)
  have ht := rpow_le_rpow_of_nonpos (half_pos q.dp) (q.σ_high hA) (sub_nonpos.mpr ha.1.le)
  have hd := ht.trans (halve ha q.dp)
  have hn := q.rem_nn x (u-v) hp.le (add_nonneg hu hv)
  have he := dust_nn a q.dp.le (add_nonneg hu hv)
  rw [Tune.multiplier,factor_form a hb hk,mul_left_comm]
  have h₁ : coeff a u v*(q.σ A/reach x (q.σ A) (u-v))^(1+a) ≤
      64*(q.rem x A (u-v) (u+v)+dust a q.δ (u+v)) := by
    rcases le_or_gt |u-v| (8*reach x (q.σ A) (u-v)) with hz|hz
    · obtain ⟨h₁,h₂⟩ := small_difference_exact ha hu hv hb (reach_ge _ _ _) (q.σ_le hp.le) hz
      exact (h₁.trans h₂).trans (by linarith only [hn])
    exact (large_coefficient q ha hA x hu hv hz).trans (by linarith only [hn,he])
  exact (mul_le_mul hd h₁
    (mul_nonneg (coeff_nn _ _ _) (rpow_nonneg (div_pos hb hk).le _))
    (mul_nonneg (by norm_num) (rpow_nonneg q.dp.le _))).trans_eq (by ring)

end Details

end Manuscript

#print axioms Manuscript.Details.large_coefficient
#print axioms Manuscript.Details.high_by_slope

