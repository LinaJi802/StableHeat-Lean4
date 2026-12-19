import StableHeat.Spectral

/-! Uniform control of the linearized absorption rate. -/
noncomputable section
namespace StableHeat.Linear
open Real Set Heat Shooting
variable {a c t L : ℝ}

def kill (a L t x : ℝ) := a * pointV a L t x ^ (a-1)

lemma kill_nn (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) (x) :
    0 ≤ kill a L t x :=
  mul_nonneg (zero_lt_one.trans ha.1).le (rpow_nonneg ((point_mild ha hL).nn _ ht _) _)

lemma kill_scaled (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) {d : ℝ} (hd : 0 < d)
    (ht : 0 < t) (x) : kill a (L*d^γ a) t x = d * kill a L (d*t) (√d*x) := by
  rw [kill,kill,scaling ha hL hd ht,
    mul_rpow (rpow_nonneg hd.le _) ((point_mild ha hL).nn _ (mul_pos hd ht) _),
    ← rpow_mul hd.le,p_mul ha.1,rpow_one]
  ring

theorem kill_error (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) :
    ∃ r > (0:ℝ), ∃ B > (0:ℝ), ∀ L ≥ c, ∀ t > 0, ∀ x,
      W a (x/√t) / t - kill a L t x ≤ B*t^(-r-1) := by
  obtain ⟨C,hC,h⟩ := point_deficit ha (d := 0) (by norm_num)
  have hp := zero_lt_one.trans ha.1
  have hη := sub_pos.mpr ha.1
  have hq := (rates ha).2.2.1
  let r := ρ a (Lambda a) * (a-1)
  let D := C*c^(-q a (Lambda a))
  have hD : 0 < D := mul_pos hC (rpow_pos_of_pos hc _)
  refine ⟨r,mul_pos (rates ha).1 hη,a*D^(a-1),mul_pos hp (rpow_pos_of_pos hD _),
    fun L hL t ht x => ?_⟩
  have hL' := hc.trans_le hL
  have hM := mul_pos hL' (rpow_pos_of_pos ht (γ a))
  obtain ⟨h₁,h₂⟩ := h _ hM (x/√t)
  have hx := (point_mild ha hM.le).nn _ zero_lt_one (x/√t)
  have h₃ : F a (x/√t) - pointV a (L*t^γ a) 1 (x/√t) ≤ D*t^(-ρ a (Lambda a)) := by
    simp only [neg_zero,zero_mul,exp_zero,mul_one,mul_rpow hL'.le (rpow_nonneg ht.le _),
      ← rpow_mul ht.le,mul_neg,gamma_q ha] at h₂
    rw [← mul_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hc hL (neg_nonpos.mpr hq.le)) hC.le) (rpow_nonneg ht.le _))
  have h₄ := (diff_power ha hx (sub_nonneg.mp h₁)).trans (rpow_le_rpow h₁ h₃ hη.le)
  rw [mul_rpow hD.le (rpow_nonneg ht.le _),← rpow_mul ht.le,neg_mul] at h₄
  rw [kill,point_scaling ha hL'.le ht,factor_power ha.1 ht hx,W,
    ← mul_div_assoc,← sub_div,← mul_sub,rpow_sub ht,rpow_one,← mul_div_assoc,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hp.le) ht.le

end StableHeat.Linear
