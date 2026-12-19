import StableHeat.Jump.Direction

/-! The concave smoothing width and its exact tangent error. -/
noncomputable section
namespace StableHeat.Jump
open Real Set

structure Tune where
  δ : ℝ
  L : ℝ
  dp : 0 < δ
  lp : 1 ≤ L

namespace Tune
variable (q : Tune) {A w j : ℝ}

def B := q.L*q.δ
def σ (A : ℝ) := q.δ*A/(q.B+A)
def slope (A : ℝ) := q.δ*q.B/(q.B+A)^2

lemma L_pos : 0 < q.L := zero_lt_one.trans_le q.lp
lemma B_pos : 0 < q.B := mul_pos q.L_pos q.dp
lemma dB : q.δ ≤ q.B := le_mul_of_one_le_left q.dp.le q.lp
lemma den (hA : 0 ≤ A) : 0 < q.B+A := add_pos_of_pos_of_nonneg q.B_pos hA
lemma σ_nn (hA : 0 ≤ A) : 0 ≤ q.σ A := div_nonneg (mul_nonneg q.dp.le hA) (q.den hA).le
lemma σ_pos (hA : 0 < A) : 0 < q.σ A := div_pos (mul_pos q.dp hA) (q.den hA.le)
lemma slope_pos (hA : 0 ≤ A) : 0 < q.slope A :=
  div_pos (mul_pos q.dp q.B_pos) (sq_pos_of_pos (q.den hA))
@[simp] lemma σ_zero : q.σ 0 = 0 := by simp [σ]
lemma σ_le (hA : 0 ≤ A) : q.σ A ≤ q.δ := by
  rw [σ,div_le_iff₀ (q.den hA)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left q.B_pos.le) q.dp.le
lemma σ_small (hA : 0 ≤ A) : q.σ A ≤ A/q.L := by
  rw [σ,div_le_div_iff₀ (q.den hA) q.L_pos]
  unfold B
  nlinarith only [sq_nonneg A]
lemma σ_low (hA : 0 ≤ A) (hl : A ≤ q.B) : A/(2*q.L) ≤ q.σ A := by
  rw [σ,div_le_div_iff₀ (by have := q.L_pos; positivity) (q.den hA)]
  unfold B at *
  nlinarith only [mul_le_mul_of_nonneg_left hl hA]
lemma σ_high (hA : q.B ≤ A) : q.δ/2 ≤ q.σ A := by
  rw [σ,div_le_div_iff₀ (by norm_num) (q.den (q.B_pos.le.trans hA))]
  linarith only [mul_le_mul_of_nonneg_left hA q.dp.le]

lemma slope_σ (hA : 0 ≤ A) : q.slope A*A ≤ q.σ A := by
  have h := q.den hA
  rw [slope,σ]
  field_simp
  linarith only [mul_nonneg q.dp.le (sq_nonneg A)]
lemma slope_L (hA : 0 ≤ A) : q.slope A ≤ q.L⁻¹ := by
  rw [slope,← one_div,div_le_div_iff₀ (sq_pos_of_pos (q.den hA)) q.L_pos,one_mul]
  have h : q.δ*q.B*q.L = q.B^2 := by unfold B; ring
  rw [h]
  exact pow_le_pow_left₀ q.B_pos.le (le_add_of_nonneg_right hA) _
lemma slope_le (hA : 0 ≤ A) : q.slope A ≤ 1 :=
  (q.slope_L hA).trans (inv_le_one_of_one_le₀ q.lp)

lemma tangent (hA : 0 ≤ A) (hw : 0 ≤ w) :
    q.σ A+q.slope A*(w-A)-q.σ w = q.slope A*(w-A)^2/(q.B+w) := by
  have ha := q.den hA
  have hb := q.den hw
  rw [σ,slope,σ]; field_simp; ring

lemma tangent_nonneg (hA : 0 ≤ A) (hw : 0 ≤ w) :
    0 ≤ q.σ A+q.slope A*(w-A)-q.σ w := by
  rw [q.tangent hA hw]
  exact div_nonneg (mul_nonneg (q.slope_pos hA).le (sq_nonneg _)) (q.den hw).le

lemma tangent_jump (hA : 0 ≤ A) (hj : 0 ≤ j) :
    q.σ A+q.slope A*j-q.σ (A+j) ≤ q.slope A*cost (q.B+A) j := by
  have he := q.tangent hA (add_nonneg hA hj)
  rw [add_sub_cancel_left,← add_assoc,mul_div_assoc] at he
  rw [he,cost]
  apply mul_le_mul_of_nonneg_left _ (q.slope_pos hA).le
  have hd := q.den hA
  exact le_min (div_le_div_of_nonneg_left (sq_nonneg _) hd (le_add_of_nonneg_right hj))
    ((div_le_iff₀ (add_pos_of_pos_of_nonneg hd hj)).mpr (by nlinarith))

lemma σ_mono (hA : 0 ≤ A) (hw : A ≤ w) : q.σ A ≤ q.σ w := by
  rw [σ,σ,div_le_div_iff₀ (q.den hA) (q.den (hA.trans hw))]
  linarith only [mul_le_mul_of_nonneg_left hw (mul_pos q.dp q.B_pos).le]

lemma width_lip (hA : 0 ≤ A) (hw : 0 ≤ w) : |q.σ w-q.σ A| ≤ |w-A| := by
  have hh {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : q.σ y-q.σ x ≤ y-x := by
    linarith only [q.tangent_nonneg hx (hx.trans hxy),
      mul_le_mul_of_nonneg_right (q.slope_le hx) (sub_nonneg.mpr hxy)]
  rcases le_total A w with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (q.σ_mono hA h))]
    exact hh hA h
  · rw [abs_sub_comm,abs_sub_comm w,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (q.σ_mono hw h))]
    exact hh hw h

end Tune
end StableHeat.Jump
