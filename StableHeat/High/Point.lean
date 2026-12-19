import StableHeat.High.Dust

/-! Lemma 2.11(i). The constant is independent of L and δ. -/
noncomputable section
namespace StableHeat.Jump
open Real Set
variable {a x b k δ u v w : ℝ}

lemma big_difference (ha : a ∈ Ioo (1:ℝ) 2) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 < b) (hc : w ≤ 2*b)
    (hz : 8*reach x b (u-v) ≤ |u-v|) :
    coeff a u v * (b/reach x b (u-v))^(1+a) ≤ 4*slack x b (u-v) w := by
  have hk := reach_pos x hb (u-v)
  have hr := div_pos hb hk
  have he := rpow_le_rpow_of_exponent_ge hr ((div_le_one hk).mpr (reach_ge _ _ _))
    (by linarith [ha.1] : 2 ≤ 1+a)
  rw [rpow_two] at he
  rw [mul_comm]
  exact (mul_le_mul he (coeff_le ha.1 hu hv) (coeff_nn _ _ _) (sq_nonneg _)).trans
    (gap_projection hb hc hz)

lemma halve (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) :
    (δ/2)^(1-a) ≤ 2*δ^(1-a) := by
  rw [div_rpow hd.le (by norm_num),div_eq_inv_mul,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    show -(1-a) = a-1 by ring]
  exact mul_le_mul_of_nonneg_right (exp_two ha) (rpow_nonneg hd.le _)

namespace Tune
variable (q : Tune) {A : ℝ}

theorem high_point (ha : a ∈ Ioo (1:ℝ) 2) (hA : q.B ≤ A) (x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    coeff a u v * q.multiplier a x A (u-v) ≤
      256*q.δ^(1-a)*(q.rem x A (u-v) (u+v) + dust a q.δ (u+v)) := by
  have hp := q.B_pos.trans_le hA
  have hb := q.σ_pos hp
  have hk := reach_pos x hb (u-v)
  have ht := rpow_le_rpow_of_nonpos (half_pos q.dp) (q.σ_high hA) (sub_nonpos.mpr ha.1.le)
  have hd := ht.trans (halve ha q.dp)
  have hn := q.rem_nn x (u-v) hp.le (add_nonneg hu hv)
  have he := dust_nn a q.dp.le (add_nonneg hu hv)
  rw [multiplier,factor_form a hb hk,mul_left_comm]
  have h₁ : coeff a u v*(q.σ A/reach x (q.σ A) (u-v))^(1+a) ≤
      128*(q.rem x A (u-v) (u+v)+dust a q.δ (u+v)) := by
    rcases le_total |u-v| (8*reach x (q.σ A) (u-v)) with hz|hz
    · exact (small_difference ha hu hv hb (reach_ge _ _ _) (q.σ_le hp.le) hz).trans
        (by linarith only [hn])
    have hc : q.σ (u+v) ≤ 2*q.σ A := by
      linarith only [q.σ_high hA,q.σ_le (add_nonneg hu hv)]
    exact (big_difference ha hu hv hb hc hz).trans
      (by linarith only [q.bregman x (u-v) hp.le (add_nonneg hu hv),hn,he])
  have h₂ := mul_le_mul hd h₁
    (mul_nonneg (coeff_nn _ _ _) (rpow_nonneg (div_pos hb hk).le _))
    (mul_nonneg (by norm_num) (rpow_nonneg q.dp.le _))
  exact h₂.trans_eq (by ring)

end Tune
end StableHeat.Jump
