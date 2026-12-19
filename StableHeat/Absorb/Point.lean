import StableHeat.Balance.Physical

/-! Collect both regimes of the jump estimates. The spatial weight is
not enlarged on the Jensen term. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands Physical
variable {a h x U : ℝ} {f g : ℝ → ℝ}
def price (a : ℝ) := 131072*Both.cap a
lemma price_pos (a) : 0 < price a := mul_pos (by norm_num) (Both.cap_pos _)

namespace Tune
variable (q : Tune)
def k (a h : ℝ) := price a*q.δ^(1-a)*heatPow a h
def penalty (a h U : ℝ) :=
  512*Both.cap a*heatPow a h*(2*q.L⁻¹*(Bands.low (2-a) q.B U + q.B*high (1-a) q.B U))

lemma k_pos (a) (hh : 0 < h) : 0 < q.k a h :=
  mul_pos (mul_pos (price_pos a) (rpow_pos_of_pos q.dp _)) (heatPow_pos _ hh)
lemma penalty_nn (a) (hh : 0 < h) (U) : 0 ≤ q.penalty a h U :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Both.cap_pos _).le) (heatPow_pos _ hh).le)
    (mul_nonneg (mul_nonneg (by norm_num) (inv_pos.mpr q.L_pos).le)
      (add_nonneg (low_nn _ _ _) (mul_nonneg q.B_pos.le (high_nn q.B_pos.le _ _))))

lemma dust_int (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    Integrable (fun y => heatTest h x y*dust a q.δ (f y+g y)) := by
  have hi : Slice (fun y => f y+g y) :=
    ⟨hf.meas.add hg.meas,fun y => add_nonneg (hf.nn _) (hg.nn _),hf.int.add hg.int⟩
  have hk := (heatTest_data hh x).toBB
  refine (hi.integral hk).mono' (hk.meas.mul (mdust a q.δ hi.meas)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (heat_pos hh _ _).le
    (dust_nn _ q.dp.le (hi.nn _))),mul_comm (f y+g y)]
  exact mul_le_mul_of_nonneg_left (dust_le _ _ _) (heat_pos hh _ _).le

lemma active_point (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (hu : q.B ≤ A h x f g) (y) :
    512*q.scalar a h x f g y ≤ q.k a h *
      (excess q h x f g y + heatTest h x y*dust a q.δ (f y+g y)) := by
  rw [scalar,minus_eq a hh,mul_assoc (heatTest _ _ _ ^ a)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (power_bound ha.1 hh x y)
    (q.high_point ha hu (D h x f g) (hf.nn y) (hg.nn y))
      (mul_nonneg (coeff_nn _ _ _) (q.multiplier_nn _ _ _ (A_nn hh hf.nn hg.nn x)))
      (mul_nonneg (mul_nonneg (Both.cap_pos _).le (heatPow_pos _ hh).le) (heat_pos hh x y).le))
    (by norm_num : (0:ℝ) ≤ 512)).trans_eq ?_
  unfold k price excess
  ring

lemma active (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (hu : q.B ≤ A h x f g) :
    512*q.S a h x f g ≤ q.k a h * (gap q h x f g + q.source a h x f g) := by
  obtain ⟨hi,he⟩ := jensen q hh hf hg x
  have hj := q.dust_int a hh hf hg x
  rw [S,source,ite_eq_left hu,← he,← integral_add hi hj,← integral_const_mul,← integral_const_mul]
  exact integral_mono ((q.scalar_bound ha.1 hh hf hg x).int.const_mul _)
    ((hi.add hj).const_mul _) (q.active_point ha hh hf hg hu)

lemma sign_penalty (a) (hh : 0 < h) (U) :
    512*(8/q.L^2 * (Both.cap a * heatPow a h) * Bands.low (2-a) q.B U) ≤ 4*q.penalty a h U := by
  have hl : 1/q.L^2 ≤ q.L⁻¹ := by
    rw [← one_div q.L]
    exact one_div_le_one_div_of_le q.L_pos (le_self_pow₀ q.lp (by decide : (2:ℕ) ≠ 0))
  have hp := mul_nonneg (Both.cap_pos a).le (heatPow_pos a hh).le
  have h₁ := mul_le_mul_of_nonneg_right hl (mul_nonneg hp (low_nn (2-a) q.B U))
  have h₂ := mul_nonneg hp (mul_nonneg (inv_pos.mpr q.L_pos).le
    (mul_nonneg q.B_pos.le (high_nn q.B_pos.le (1-a) U)))
  unfold penalty
  simp only [div_eq_mul_inv] at *
  linarith only [h₁,h₂]

lemma collect (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    q.J a h x f g ≤ q.k a h * gap q h x f g +
      (q.k a h*q.source a h x f g + 5*q.penalty a h (A h x f g) + 512*q.R a h x f g) := by
  have he : q.J a h x f g ≤ 512*q.S a h x f g + q.penalty a h (A h x f g) :=
    q.simplified ha hh hf hg x
  rcases le_total (A h x f g) q.B with hu|hu
  · linarith only [he,q.sign_bound ha hh hf hg hu,q.sign_penalty a hh (A h x f g),
      mul_nonneg (q.k_pos a hh).le (gap_nn q hh hf hg x),
      mul_nonneg (q.k_pos a hh).le (q.source_nn a hh hf.nn hg.nn x)]
  · linarith only [he,q.active ha hh hf hg hu,q.R_nn a hh hf hg x,q.penalty_nn a hh (A h x f g)]

end Tune
end StableHeat.Jump
