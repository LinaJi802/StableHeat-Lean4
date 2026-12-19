import StableHeat.Dynkin.Kernel

/-! Pointwise estimates for the two noise coefficients. -/
noncomputable section
namespace StableHeat.Jump
open Real Set MeasureTheory SPDE.Dynkin
variable {a x y z : ℝ}

def coeff (a x y : ℝ) := |root a x - root a y| ^ a
lemma coeff_nn (a x y) : 0 ≤ coeff a x y := rpow_nonneg (abs_nonneg _) _
lemma coeff_symm (a x y) : coeff a x y = coeff a y x := by rw [coeff,coeff,abs_sub_comm]
lemma root_mono (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ y) : root a x ≤ root a y :=
  rpow_le_rpow hx h (by positivity)

lemma coeff_order (ha : 1 < a) (hy : 0 ≤ y) (h : y ≤ x) :
    coeff a x y ≤ x-y := by
  have hp := zero_lt_one.trans ha
  have hn := sub_nonneg.mpr (root_mono hp hy h)
  have he := add_rpow_le_rpow_add hn (root_nonneg a hy) ha.le
  rw [sub_add_cancel,root_pow hp hy,root_pow hp (hy.trans h)] at he
  rw [coeff,abs_of_nonneg hn]
  exact le_sub_iff_add_le.mpr he

lemma coeff_le (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    coeff a x y ≤ |x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact coeff_order ha hy h
  · rw [coeff_symm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]; exact coeff_order ha hx h

lemma coeff_sum (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    coeff a x y ≤ x+y := (coeff_le ha hx hy).trans (by rw [abs_le]; constructor <;> linarith)

lemma coeff_scale (ha : 0 < a) (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    coeff a (z*x) (z*y) = z*coeff a x y := by
  simp only [coeff,root,mul_rpow hz hx,mul_rpow hz hy,← mul_sub,abs_mul,
    abs_of_nonneg (rpow_nonneg hz (1/a)),mul_rpow (rpow_nonneg hz (1/a)) (abs_nonneg _)]
  rw [← rpow_mul hz,one_div,inv_mul_cancel₀ ha.ne',rpow_one]

lemma plus_le (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (root a x+root a y)^a ≤ 2^a*(x+y) := by
  have hp := zero_lt_one.trans ha
  have he : root a x+root a y ≤ 2*root a (x+y) := by
    rw [two_mul]
    exact add_le_add (root_mono hp hx (by linarith)) (root_mono hp hy (by linarith))
  refine (rpow_le_rpow (add_nonneg (root_nonneg a hx) (root_nonneg a hy)) he hp.le).trans_eq ?_
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (root_nonneg _ (add_nonneg hx hy)),
    root_pow hp (add_nonneg hx hy)]

lemma coeff_sharp_order (ha : 1 < a) (hy : 0 ≤ y) (h : y ≤ x) (hx : 0 < x) :
    coeff a x y ≤ x^(1-a) * |x-y|^a := by
  have hp := zero_lt_one.trans ha
  have he : y/x ≤ root a y / root a x := by
    rw [root,root,← div_rpow hy hx.le]
    exact self_le_rpow_of_le_one (div_nonneg hy hx.le) ((div_le_one hx).mpr h)
      ((div_le_one hp).mpr ha.le)
  have hr : 0 < root a x := rpow_pos_of_pos hx _
  have h₁ : root a x - root a y ≤ root a x * (|x-y|/x) := by
    rw [abs_of_nonneg (sub_nonneg.mpr h),sub_div,div_self hx.ne',mul_sub,mul_one]
    rw [sub_le_sub_iff_left,mul_comm]
    exact (le_div_iff₀ hr).mp he
  have hn := sub_nonneg.mpr (root_mono hp hy h)
  rw [coeff,abs_of_nonneg hn]
  refine (rpow_le_rpow hn h₁ hp.le).trans_eq ?_
  rw [mul_rpow hr.le (by positivity),root_pow hp hx.le,div_rpow (abs_nonneg _) hx.le,
    rpow_sub hx,rpow_one]
  ring

lemma coeff_sharp (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < x+y) :
    coeff a x y ≤ 2^(a-1) * (x+y)^(1-a) * |x-y|^a := by
  have one {u v : ℝ} (hv : 0 ≤ v) (h : v ≤ u) (h₀ : 0 < u+v) :
      coeff a u v ≤ 2^(a-1)*(u+v)^(1-a)* |u-v|^a := by
    refine (coeff_sharp_order ha hv h (by linarith)).trans (mul_le_mul_of_nonneg_right ?_
      (rpow_nonneg (abs_nonneg _) _))
    refine (rpow_le_rpow_of_nonpos (half_pos h₀) (by linarith : (u+v)/2 ≤ u)
      (sub_nonpos.mpr ha.le)).trans_eq ?_
    rw [div_rpow h₀.le (by norm_num),show a-1 = -(1-a) by ring,
      rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_eq_inv_mul]
  rcases le_total y x with h|h
  · exact one hy h hw
  · rw [coeff_symm,add_comm x y,abs_sub_comm]
    exact one hx h (by linarith)

end StableHeat.Jump
