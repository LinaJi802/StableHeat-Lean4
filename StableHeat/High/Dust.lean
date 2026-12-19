import StableHeat.High.Projection
import StableHeat.Jump.Bias

/-! The other part of the high-density bound. Here the local difference
is no more than eight times the one-sided radius. -/
noncomputable section
namespace StableHeat.Jump
open Real Set
variable {a x b k δ u v : ℝ}

def dust (a δ w : ℝ) := min w (δ^a*w^(1-a))
lemma dust_nn (a) {w} (hd : 0 ≤ δ) (hw : 0 ≤ w) : 0 ≤ dust a δ w :=
  le_min hw (mul_nonneg (rpow_nonneg hd _) (rpow_nonneg hw _))
lemma dust_le (a δ w) : dust a δ w ≤ w := min_le_left _ _
@[simp] lemma dust_zero (a) (hd : 0 ≤ δ) : dust a δ 0 = 0 := by
  unfold dust
  by_cases h : (1:ℝ)-a = 0
  · have he : a = 1 := by linarith
    rw [he,sub_self,rpow_zero,mul_one,rpow_one]
    exact min_eq_left hd
  · simp [zero_rpow h]

lemma exp_two (ha : a ∈ Ioo (1:ℝ) 2) : (2:ℝ)^(a-1) ≤ 2 := by
  have he := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show a-1 ≤ 1 by linarith [ha.2])
  simpa using he

lemma factor_form (a) (hb : 0 < b) (hk : 0 < k) :
    factor a b k = b^(1-a)*(b/k)^(1+a) := by
  rw [factor,div_rpow hb.le hk.le,← mul_div_assoc,← rpow_add hb,
    show 1-a+(1+a) = 2 by ring,rpow_two]

lemma small_difference (ha : a ∈ Ioo (1:ℝ) 2) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 < b) (hk : b ≤ k) (hd : b ≤ δ) (hz : |u-v| ≤ 8*k) :
    coeff a u v * (b/k)^(1+a) ≤ 128*dust a δ (u+v) := by
  have hp := hb.trans_le hk
  have hd' := hb.trans_le hd
  have ht := zero_lt_one.trans ha.1
  have hs := add_nonneg hu hv
  have hr := div_pos hb hp
  have hl := (div_le_one hp).mpr hk
  have he : coeff a u v * (b/k)^(1+a) ≤ u+v :=
    (mul_le_of_le_one_right (coeff_nn _ _ _) (rpow_le_one hr.le hl (by positivity))).trans
      (coeff_sum ha.1 hu hv)
  rcases hs.eq_or_lt with h₀|hw
  · rw [← h₀,dust_zero _ hd'.le,mul_zero]; exact he.trans h₀.ge
  rw [dust,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 128)]
  refine le_min (by linarith) ?_
  have h₁ : |u-v| * (b/k) ≤ 8*δ := by
    refine (mul_le_mul_of_nonneg_right hz hr.le).trans ?_
    rw [mul_assoc 8 k, mul_div_cancel₀ _ hp.ne']
    linarith
  have h₂ : (8:ℝ)^a ≤ 64 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) ha.2.le).trans_eq (by norm_num)
  refine (mul_le_mul (coeff_sharp ha.1 hu hv hw)
    (rpow_le_rpow_of_exponent_ge hr hl (by linarith : a ≤ 1+a)) (by positivity)
    (by positivity)).trans ?_
  rw [mul_assoc,← mul_rpow (abs_nonneg _) hr.le]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h₁ ht.le)
    (by positivity)).trans ?_
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 8) hd'.le]
  have hc : 2^(a-1)*(8:ℝ)^a ≤ 128 :=
    (mul_le_mul (exp_two ha) h₂ (by positivity) (by norm_num)).trans_eq (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hc
    (mul_nonneg (rpow_nonneg hd'.le a) (rpow_nonneg hw.le (1-a)))]

end StableHeat.Jump
