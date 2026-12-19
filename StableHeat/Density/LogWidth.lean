import StableHeat.Density.Geometry
import StableHeat.Heat.Constant

/-! Control of a large heat source by a logarithmically wider Gaussian. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Heat Linear
variable {a b h L r w u A B : ℝ} {f g : ℝ → ℝ}

def logWidth (a h b : ℝ) := 1+log (h^γ a / b)

lemma width_ge (hb : 0 < b) (hle : b ≤ h^γ a) : 1 ≤ logWidth a h b :=
  le_add_of_nonneg_right (log_nonneg ((one_le_div hb).mpr hle))

lemma log_cut (hr : 1 ≤ r) (_hw : 0 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ≤ A) (hv : u ≤ B*r*exp (-w)) :
    u ≤ (A*exp 1+B)*exp (-w/(1+log r)) := by
  have hl := log_nonneg hr
  have hd : 0 < 1+log r := by positivity
  rcases le_total w (1+log r) with hk | hk
  · apply hu.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB) (exp_pos _).le)
    rw [mul_assoc,← exp_add]
    apply le_mul_of_one_le_right hA
    rw [one_le_exp_iff]
    have h := (div_le_one hd).mpr hk
    rw [neg_div]
    linarith
  · have he : r*exp (-w) ≤ exp (-w/(1+log r)) := by
      rw [← exp_log (zero_lt_one.trans_le hr),← exp_add,log_exp,exp_le_exp,le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_right hk hl]
    rw [mul_assoc] at hv
    exact hv.trans (mul_le_mul (le_add_of_nonneg_left (by positivity))
      he (by positivity) (by positivity))

def heatCap (a : ℝ) := (a-1)^(-p a)*exp 1+Form.Z
lemma heatCap_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < heatCap a :=
  add_pos (mul_pos (rpow_pos_of_pos (sub_pos.mpr ha.1) _) (exp_pos _)) Form.Z_pos

lemma delta_two (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hh : 0 < h) (hb : 0 < b) (hle : b ≤ h^γ a) (x z : ℝ)
    (he : ∀ w, g w = b⁻¹ * heatTest h x w) :
    delta a f g h z ≤ heatCap a * h^(-p a) *
      exp (-((z-x)^2)/(4*h*logWidth a h b)) := by
  have hz := Form.Z_pos
  have h₁ : delta a f g h z ≤ (a-1)^(-p a)*h^(-p a) :=
    (sub_le_self _ ((hf.sol ha _).nn _)).trans (hg.universal ha hh _)
  have h₂ : delta a f g h z ≤ Form.Z*h^(-p a)*(h^γ a/b)*exp (-((z-x)^2/(4*h))) := by
    apply ((sub_le_self _ ((hf.sol ha _).nn _)).trans (hg.le ha _ _)).trans
    rw [funext he,heatTest_prop (inv_pos.mpr hb).le hh hh.le,K,
      mul_add,show 2*h+2*h = 4*h by ring,neg_div,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hz.le
      (sqrt_pos_of_pos hh) (sqrt_le_sqrt (le_add_of_nonneg_right hh.le))) (inv_pos.mpr hb).le).trans_eq
    have hq := power_half a hh
    rw [rpow_neg hh.le,← sqrt_eq_rpow] at hq
    rw [show Form.Z/√h = Form.Z*(√h)⁻¹ from div_eq_mul_inv _ _,hq]
    ring
  have hp := sub_pos.mpr ha.1
  have e := log_cut ((one_le_div hb).mpr hle)
    (show 0 ≤ (z-x)^2/(4*h) by positivity)
    (by positivity : 0 ≤ (a-1)^(-p a)*h^(-p a)) (by positivity : 0 ≤ Form.Z*h^(-p a))
    h₁ h₂
  apply e.trans_eq
  rw [heatCap,logWidth,← neg_div,div_div]
  ring_nf

lemma widened (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hh : 0 < h) (hb : 0 < b) (hle : b ≤ h^γ a) (x : ℝ)
    (he : ∀ w, g w = b⁻¹ * heatTest h x w) (z) :
    delta a f g h z ≤ (heatCap a * h^(-p a)*(√(2*h*logWidth a h b)/Form.Z)) *
      heatTest (2*h*logWidth a h b) x z := by
  apply (delta_two ha hf hg hh hb hle x z he).trans_eq
  have hw := zero_lt_one.trans_le (width_ge hb hle)
  have hs : 0 < 2*h*logWidth a h b := by positivity
  have hz := Form.Z_pos
  rw [heatTest,K,show 2*(2*h*logWidth a h b) = 4*h*logWidth a h b by ring]
  field_simp

end StableHeat.SPDE
