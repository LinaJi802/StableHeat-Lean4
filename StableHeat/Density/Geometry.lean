import StableHeat.Density.Difference

/-! The Gaussian comparison on the natural scale in Lemma 2.6. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Heat Linear
variable {a c h H v t b x y J ε : ℝ}

lemma K_envelope (hv : 0 < v) (hH : 0 < H) (x y z : ℝ)
    (h : (z-y)^2*v ≤ 4*H*(z-x)^2 + 8*H*v*J) :
    K v (z-x) ≤ Form.Z/√v * exp J * Linear.E (1/8) ((z-y)/√H) := by
  have hz := Form.Z_pos
  rw [K,Linear.E,mul_assoc,← exp_add,div_pow,sq_sqrt hH.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  field_simp
  linarith only [h]

def geom (J : ℝ) := Form.Z * √2 * exp (J^2)
lemma geom_pos (J) : 0 < geom J := mul_pos (mul_pos Form.Z_pos (by positivity)) (exp_pos _)

lemma nearby_bound (hv : 0 < v) (hH : 0 < H) (hvH : v ≤ 2*H) (hHv : H ≤ 2*v)
    (hh : 0 < h) (hhv : h ≤ v) (hj : |x-y| ≤ J*√h) (z : ℝ) :
    K v (z-x) ≤ geom J * H^(-(1/2:ℝ)) * Linear.E (1/8) ((z-y)/√H) := by
  have hj' : (x-y)^2 ≤ J^2*v := by
    have h₁ := (sq_le_sq₀ (abs_nonneg (x-y)) ((abs_nonneg _).trans hj)).mpr hj
    rw [sq_abs,mul_pow,sq_sqrt hh.le] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left hhv (sq_nonneg J))
  have hd : (z-y)^2 ≤ 2*(z-x)^2+2*(x-y)^2 := by nlinarith [sq_nonneg (z-x-(x-y))]
  have hv' := mul_le_mul_of_nonneg_right hvH (sq_nonneg (z-x))
  have hj'' := mul_le_mul_of_nonneg_left hvH (sq_nonneg J)
  have hq : (z-y)^2*v ≤ 4*H*(z-x)^2 + 8*H*v*J^2 := by
    have he : (x-y)^2 ≤ 4*H*J^2 :=
      hj'.trans (by linarith [mul_nonneg hH.le (sq_nonneg J)])
    linarith only [mul_le_mul_of_nonneg_right hd hv.le,hv',mul_le_mul_of_nonneg_right he hv.le]
  have hs : (√v)⁻¹ ≤ √2 * (√H)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (sqrt_pos_of_pos hH),inv_mul_eq_div,
      div_le_iff₀ (sqrt_pos_of_pos hv),← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt hHv
  apply (K_envelope hv hH x y z hq).trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [geom,rpow_neg hH.le,← sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs Form.Z_pos.le) (exp_pos (J^2)).le).trans_eq ?_
  ring

lemma power_half (a : ℝ) (hH : 0 < H) :
    H^(-(1/2:ℝ)) = H^(-p a) * H^γ a := by
  rw [← rpow_add hH,γ]
  congr 1; ring

lemma joint_initial (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hh : 0 < h)
    (he : 0 < ε) (ht : 0 < t) (hth : h ≤ t) (hch : c*h ≤ t)
    (htH : t ≤ H) (hHt : H ≤ 2*t) (hj : |x-y| ≤ J*√h)
    {f} (hf : Data f) (z : ℝ) :
    delta a f (fun w => f w + ε*heatTest (c*h) x w) t z ≤
      H^(-p a)*((ε*geom J*H^γ a)*Linear.E (1/8) ((z-y)/√H)) := by
  have hv := mul_pos hc hh
  have hH := ht.trans_le htH
  have hg := (heatTest_data hv x).scale he.le
  have hi := delta_free ha hf (hf.add hg) (fun w => le_add_of_nonneg_right (hg.nn w)) t z
  simp only [add_sub_cancel_left] at hi
  rw [heatTest_prop he.le hv ht.le] at hi
  have h₁ : t ≤ t+c*h := le_add_of_nonneg_right hv.le
  have hk := nearby_bound (ht.trans_le h₁) hH (by linarith) (by linarith)
    hh (hth.trans h₁) hj z
  apply hi.trans ((mul_le_mul_of_nonneg_left hk he.le).trans_eq ?_)
  rw [power_half a hH]
  ring

end StableHeat.SPDE
