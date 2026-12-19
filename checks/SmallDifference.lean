import checks.UnitCoefficient
import StableHeat.High.Point

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)
variable {δ : ℝ}

theorem small_difference_exact (ha : a ∈ Ioo (1:ℝ) 2) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 < b) (hk : b ≤ k) (hd : b ≤ δ) (hz : |u-v| ≤ 8*k) :
    let m := min (u+v) ((u+v)^(1-a)*(|u-v| *b/k)^a)
    coeff a u v * (b/k)^(1+a) ≤ m ∧ m ≤ 64*dust a δ (u+v) := by
  have hp := hb.trans_le hk
  have hr := div_pos hb hp
  have hl := (div_le_one hp).mpr hk
  have hd' := hb.trans_le hd
  have ht := zero_lt_one.trans ha.1
  have hw := add_nonneg hu hv
  constructor
  · refine le_min ((mul_le_of_le_one_right (coeff_nn _ _ _) (rpow_le_one hr.le hl
      (by positivity))).trans (coeff_sum ha.1 hu hv)) ?_
    have hu' := (le_min_iff.mp (coefficient_one ha.1 hu hv)).2
    refine (mul_le_mul hu' (rpow_le_rpow_of_exponent_ge hr hl
      (by linarith : a ≤ 1+a)) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_assoc,← mul_rpow (abs_nonneg _) hr.le,mul_div_assoc]
  rw [dust,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 64)]
  apply le_min
  · exact (min_le_left _ _).trans (by linarith)
  have h₁ : |u-v| *b/k ≤ 8*δ := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hz hb.le,mul_le_mul_of_nonneg_right hd hp.le]
  have h₂ : (8:ℝ)^a ≤ 64 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) ha.2.le).trans_eq (by norm_num)
  refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) h₁ ht.le) (by positivity)).trans ?_)
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 8) hd'.le]
  linarith only [mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (rpow_nonneg hd'.le a) (rpow_nonneg hw (1-a)))]

end Details

end Manuscript

#print axioms Manuscript.Details.small_difference_exact

