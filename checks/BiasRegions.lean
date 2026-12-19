import checks.LocalCalculation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma slope_tail (hA : 0 < A) :
    q.slope A ≤ q.L⁻¹*(q.B/A)^2 := by
  have hL := q.L_pos
  have hb := q.B_pos
  have hd := q.dp
  calc
    _ ≤ q.δ*q.B/A^2 := div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos hA) (pow_le_pow_left₀ hA.le (le_add_of_nonneg_left hb.le) 2)
    _ = _ := by unfold Tune.B; field_simp

lemma bias_low (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A) (hl : A ≤ q.B) :
    A/(2*q.L) ≤ q.σ A ∧ q.σ A ≤ A/q.L ∧ q.slope A ≤ q.L⁻¹ ∧
    A*q.error a A ≤ 2*q.L⁻¹*A^(2-a) := by
  refine ⟨q.σ_low hA.le hl,q.σ_small hA.le,q.slope_L hA.le,?_⟩
  rw [show 2-a = 1-a+1 by ring,rpow_add_one hA.ne']
  refine (mul_le_mul_of_nonneg_left (q.error_bound ha hA) hA.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (q.slope_L hA.le)
    (mul_pos hA (rpow_pos_of_pos hA (1-a))).le]

lemma bias_high (ha : a ∈ Ioo (1:ℝ) 2) (hl : q.B ≤ A) :
    q.δ/2 ≤ q.σ A ∧ q.slope A ≤ q.L⁻¹*(q.B/A)^2 ∧
    A*q.error a A ≤ 2*q.L⁻¹*q.B*A^(1-a) := by
  have hA := q.B_pos.trans_le hl
  have hs := slope_tail q hA
  refine ⟨q.σ_high hl,hs,?_⟩
  have hv : q.slope A * A ≤ q.L⁻¹*q.B := by
    have h := (div_le_one hA).mpr hl
    have hp := div_nonneg q.B_pos.le hA.le
    have hL := q.L_pos
    refine (mul_le_mul_of_nonneg_right (hs.trans
      (mul_le_mul_of_nonneg_left (show (q.B/A)^2 ≤ q.B/A by nlinarith) (inv_pos.mpr hL).le)) hA.le).trans_eq ?_
    rw [mul_assoc,div_mul_cancel₀ _ hA.ne']
  refine (mul_le_mul_of_nonneg_left (q.error_bound ha hA) hA.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hv (rpow_nonneg hA.le (1-a))]

end Details

end Manuscript

#print axioms Manuscript.Details.slope_tail
#print axioms Manuscript.Details.bias_low
#print axioms Manuscript.Details.bias_high

