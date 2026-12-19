import checks.MarkDecomposition

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma cost_constant_le (ha : a ∈ Ioo (1:ℝ) 2) : costConstant a ≤ 16 := by
  have h := (cost_budget ha zero_lt_one (by norm_num : (0:ℝ) ≤ 1)).le
  rw [levy_cost_exact ha zero_lt_one zero_le_one] at h
  simpa only [one_rpow,mul_one] using h

lemma horizontal_price (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A)
    (he : z = 0 → e = 0) (D : ℝ) :
    Budget (nu a) (fun ℓ => scalarRemainder (q.σ A) D (orientation z) (2*|e| *ℓ))
      (256*(|e|^a * q.multiplier a D A z)) := by
  have hb := q.σ_pos hA
  refine (scalar_estimate ha hb (orientation_unit z) D
    (show 0 ≤ 2*|e| from by positivity)).bigger ?_
  by_cases hz : z = 0
  · simp only [he hz,abs_zero,mul_zero,zero_rpow (zero_lt_one.trans ha.1).ne',
      zero_mul,le_refl]
  rw [orientation_right hz,mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)]
  have hk := q.multiplier_nn a D z hA.le
  have he' := mul_le_mul (cost_constant_le ha) (doubled ha)
    (rpow_nonneg (by norm_num) _) (by norm_num)
  have hc := mul_le_mul_of_nonneg_right he' (mul_nonneg (rpow_nonneg (abs_nonneg e) a) hk)
  unfold Tune.multiplier Jump.factor at hc ⊢
  linarith only [hc]

lemma vertical_price (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A)
    (hj : 0 ≤ j) (D : ℝ) :
    Budget (nu a) (fun ℓ => verticalError (q.σ A) D (q.slope A*j*ℓ))
      (128*(j^a*(q.slope A^a * q.σ A^(1-a)))) := by
  have hp := q.slope_pos hA.le
  have hb := q.σ_pos hA
  refine (vertical_charge ha hb D (mul_nonneg hp.le hj)).bigger ?_
  rw [mul_rpow hp.le hj]
  have hc := mul_le_mul_of_nonneg_right (cost_constant_le ha)
    (mul_nonneg (mul_nonneg (rpow_nonneg hp.le a) (rpow_nonneg hj a))
      (rpow_nonneg hb.le (1-a)))
  linarith only [hc]

end Details

end Manuscript

#print axioms Manuscript.Details.cost_constant_le
#print axioms Manuscript.Details.horizontal_price
#print axioms Manuscript.Details.vertical_price

