import StableHeat.Density.LogWidth

/-! Propagation from the widened Gaussian scale to the observation time. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Heat Linear
variable {a h b L H s t v : ℝ} {f g : ℝ → ℝ}

def factor (a : ℝ) := heatCap a * 2^p a
lemma factor_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < factor a := mul_pos (heatCap_pos ha) (by positivity)

lemma heat_envelope (ht : 0 < t) (hH : 0 < H) (hv : 2*t ≤ v) (hv' : v ≤ 4*H) (x z) :
    √(2*t)/Form.Z * heatTest v x z ≤ Linear.E (1/8) ((z-x)/√H) := by
  have hz := Form.Z_pos
  have hvp := (show 0 < 2*t by positivity).trans_le hv
  have hi : (z-x)^2*v ≤ 4*H*(z-x)^2 + 8*H*v*0 := by
    rw [mul_zero,add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_right hv' (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left (K_envelope hvp hH x x z hi) (by positivity :
    0 ≤ √(2*t)/Form.Z)).trans
  rw [exp_zero,mul_one,← mul_assoc,div_mul_div_cancel₀ hz.ne']
  exact mul_le_of_le_one_left (exp_pos _).le
    ((div_le_one (sqrt_pos_of_pos hvp)).mpr (sqrt_le_sqrt hv))

lemma delta_wide_initial (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hfg : ∀ z, f z ≤ g z) (hh : 0 < h) (hb : 0 < b) (hle : b ≤ h^γ a) (x : ℝ)
    (he : ∀ w, g w = b⁻¹ * heatTest h x w)
    (hL : L = logWidth a h b) (ht : t = h*L) (hH : H = t+h) (z) :
    delta a f g t z ≤ H^(-p a)*((factor a * L^p a)*Linear.E (1/8) ((z-x)/√H)) := by
  have hw : 1 ≤ L := hL.symm ▸ width_ge hb hle
  have hw' := zero_lt_one.trans_le hw
  have hht : h ≤ t := by rw [ht]; exact le_mul_of_one_le_right hh.le hw
  have htp := hh.trans_le hht
  have hHp := hH.symm ▸ add_pos htp hh
  have hu : 0 < 2*t := by positivity
  have hz := Form.Z_pos
  have hc := heatCap_pos ha
  let C := heatCap a * h^(-p a)*(√(2*t)/Form.Z)
  have hC : 0 < C := by unfold C; positivity
  have hd (w) : delta a f g h w ≤ C * heatTest (2*t) x w := by
    unfold C
    rw [ht,hL,← mul_assoc (2:ℝ) h]
    exact widened ha hf hg hh hb hle x he w
  have hk := P_mono (((hg.sol ha h).toBB).sub (hf.sol ha h).toBB)
    (((heatTest_data hu x).scale hC.le).toBB) hd (t-h) z
  have hi := (delta_restart ha hf hg hfg hh hht z).trans hk
  rw [heatTest_prop hC.le hu (sub_nonneg.mpr hht)] at hi
  have hq := heat_envelope htp hHp (v := t-h+2*t) (by linarith) (by linarith) x z
  apply hi.trans
  unfold C
  rw [mul_assoc (heatCap a * _) (√(2*t)/Form.Z),← mul_assoc (H^(-p a))]
  refine mul_le_mul ?_ hq (mul_nonneg (by positivity) (K_pos (show 0 < t-h+2*t by linarith) _).le)
    (mul_nonneg (by positivity) (mul_nonneg (factor_pos ha).le (by positivity)))
  have hp := (zero_lt_one.trans (one_lt_p ha)).le
  have hw'' : H ≤ 2*L*h := by nlinarith
  have hv := rpow_le_rpow hHp.le hw'' hp
  rw [mul_rpow (by positivity) hh.le,mul_rpow (by norm_num) hw'.le] at hv
  rw [factor,rpow_neg hHp.le,rpow_neg hh.le]
  field_simp
  linarith only [hv]

def smallRate (a h b : ℝ) := h^(ρ a (Lambda a)) * logWidth a h b^(Lambda a+1/2)

lemma combine_width (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hL : 1 ≤ L)
    (hH : 0 < H) (hle : H ≤ 2*h*L) :
    L^p a * H^ρ a (Lambda a) ≤ 2^ρ a (Lambda a) * (h^ρ a (Lambda a) * L^(Lambda a+1/2)) := by
  have hLp := zero_lt_one.trans_le hL
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow hH.le hle (rates ha).1.le)
    (rpow_nonneg hLp.le (p a))).trans_eq
  rw [mul_rpow (by positivity) hLp.le,mul_rpow (by norm_num) hh.le,
    show Lambda a+1/2 = p a + ρ a (Lambda a) by rw [ρ]; ring,rpow_add hLp]
  ring

lemma smallRate_pos (_ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hb : 0 < b) (hle : b ≤ h^γ a) :
    0 < smallRate a h b :=
  mul_pos (rpow_pos_of_pos hh _) (rpow_pos_of_pos (zero_lt_one.trans_le (width_ge hb hle)) _)

end StableHeat.SPDE
