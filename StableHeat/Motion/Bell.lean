import StableHeat.Motion.Gauge

/-! Scaled Gaussian bounds for the physical heat evolution. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


def amp (l t : ℝ) := t^(-(l+1/2))
def bell (l d t x : ℝ) := amp l t * exp (-d*(x/√t)^2)
abbrev wide (l : ℝ) := bell l (1/3)

lemma amp_pos (l : ℝ) (ht : 0 < t) : 0 < amp l t := rpow_pos_of_pos ht _
lemma bell_pos (l d : ℝ) (ht : 0 < t) (x) : 0 < bell l d t x :=
  mul_pos (amp_pos _ ht) (exp_pos _)
lemma bell_le (l : ℝ) (hd : 0 ≤ d) (ht : 0 < t) (x) : bell l d t x ≤ amp l t :=
  mul_le_of_le_one_right (amp_pos _ ht).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sq_nonneg _)))
lemma bell_bb (l : ℝ) (hd : 0 ≤ d) (ht : 0 < t) : BB (bell l d t) :=
  BB.of_nonneg (by unfold bell; fun_prop) (fun x => (bell_pos _ _ ht _).le) (bell_le l hd ht)
lemma wide_bb (l : ℝ) (ht : 0 < t) : BB (wide l t) := bell_bb l (by norm_num) ht
lemma bell_anti (l : ℝ) (ht : 0 < t) (h : b ≤ d) (x) : bell l d t x ≤ bell l b t x :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))) (amp_pos _ ht).le

lemma bell_tail {ε : ℝ} (h : b < d) (hε : 0 < ε) (A : ℝ) :
    ∃ R > 0, ∀ l, ∀ t > 0, ∀ x, R ≤ |x/√t| → A * bell l d t x ≤ ε * bell l b t x := by
  let R := max 1 (A / (ε*(d-b)))
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨R,zero_lt_one.trans_le hR,fun l t ht x hx => ?_⟩
  let z := x/√t
  have hz : R ≤ z^2 := by nlinarith [sq_abs z,show R ≤ |z| from hx]
  have h₁ : A ≤ ε * exp ((d-b)*z^2) := by
    have h₂ : A ≤ z^2*(ε*(d-b)) := (div_le_iff₀ (mul_pos hε (sub_pos.mpr h))).mp
      ((le_max_right _ _).trans hz)
    linarith only [h₂,mul_le_mul_of_nonneg_left (add_one_le_exp ((d-b)*z^2)) hε.le,hε]
  apply (mul_le_mul_of_nonneg_right h₁ (bell_pos _ _ ht _).le).trans
  unfold bell
  rw [show -b*(x/√t)^2 = (d-b)*z^2 + -d*(x/√t)^2 by unfold z; ring,exp_add]
  exact le_of_eq (by ring)

lemma bell_inside (l : ℝ) (h : b ≤ d) (ht : 0 < t) (hx : |x/√t| ≤ C) :
    bell l b t x ≤ exp ((d-b)*C^2) * bell l d t x := by
  have hz : (x/√t)^2 ≤ C^2 := by nlinarith [sq_abs (x/√t),abs_nonneg (x/√t)]
  unfold bell
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (amp_pos _ ht).le
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr h)]

lemma amp_eq (l : ℝ) (ht : 0 < t) : amp l t = t^(-l)/√t := by
  rw [amp,neg_add, rpow_add ht, rpow_neg ht.le, rpow_neg ht.le,
    ← sqrt_eq_rpow,div_eq_mul_inv]

lemma bell_K (l : ℝ) (ht : 0 < t) (hc : 0 < c) (x) :
    t^(-l)*K (c*t) x = (Form.Z/√c) * bell l (1/(2*c)) t x := by
  rw [K,bell,amp_eq _ ht,sqrt_mul hc.le,div_pow,sq_sqrt ht.le,
    show -(x^2)/(2*(c*t)) = -(1/(2*c))*(x^2/t) by ring]
  ring

lemma K_thin (l : ℝ) (ht : 0 < t) (x) :
    t^(-l)*K t x = Form.Z * bell l (1/2) t x := by
  simpa using bell_K l ht zero_lt_one x

lemma K_wide (l : ℝ) (ht : 0 < t) (x) :
    t^(-l)*K (3/2*t) x = (Form.Z/√(3/2)) * wide l t x := by
  convert bell_K l ht (c := 3/2) (by norm_num) x using 3
  norm_num

lemma belled (l : ℝ) (ht : 0 < t) (hc : 0 < c) (x) :
    bell l (1/(2*c)) t x = (√c/Form.Z*t^(-l)) * K (c*t) x := by
  rw [mul_assoc,bell_K _ ht hc]
  have hz := Form.Z_pos
  field_simp

lemma normalized_K (l : ℝ) (ht : 0 < t) (hc : 0 < c) (x) :
    K (c*t) x = t^l*(Form.Z/√c) * bell l (1/(2*c)) t x := by
  rw [mul_assoc,← bell_K _ ht hc,← mul_assoc,← rpow_add ht,add_neg_cancel,rpow_zero,one_mul]

lemma heat_bell (l : ℝ) (hs : 0 < s) (hst : s ≤ t) (hc : 0 < c) (hd : 0 < d)
    (he : t-s+c*s = d*t) (x) :
    P (t-s) (bell l (1/(2*c)) s) x =
    (t/s)^l * (√c/√d) * bell l (1/(2*d)) t x := by
  have ht := hs.trans_le hst
  have hk : P (t-s) (K (c*s)) x = K (d*t) x := by
    simpa [he] using P_K (sub_nonneg.mpr hst) (mul_pos hc hs) x 0
  rw [show bell l (1/(2*c)) s = _ from funext (belled l hs hc),P_scale,hk,
    normalized_K l ht hd,div_rpow ht.le hs.le,rpow_neg hs.le]
  have hz := Form.Z_pos
  field_simp

lemma heat_wide (hl : 0 ≤ l) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 2*s) (x) :
    P (t-s) (wide l s) x ≤ 2^l*√(3/2)*wide l t x := by
  let d := (t-s+3/2*s)/t
  have hp := hs.trans_le hst
  have hd : 1 ≤ d := (le_div_iff₀ hp).mpr (by linarith)
  have hu : d ≤ 3/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hd' := zero_lt_one.trans_le hd
  have hh := heat_bell l hs hst (c := 3/2) (by norm_num) hd' (div_mul_cancel₀ _ hp.ne').symm x
  rw [show (1:ℝ)/(2*(3/2)) = 1/3 by norm_num] at hh
  rw [wide,hh]
  exact mul_le_mul (mul_le_mul (rpow_le_rpow (by positivity) ((div_le_iff₀ hs).mpr ht) hl)
    (div_le_self (by positivity) (Real.one_le_sqrt.mpr hd)) (by positivity) (by positivity))
    (bell_anti _ hp (one_div_le_one_div_of_le (by positivity) (by linarith)) _)
    (bell_pos _ _ hp _).le (by positivity)

lemma heat_wide_two (l : ℝ) (hs : 0 < s) (x) :
    P (2*s-s) (wide l s) x ≤ 2^l*√(3/2)*bell l (2/5) (2*s) x := by
  have hh := heat_bell l hs (t := 2*s) (by linarith) (c := 3/2) (by norm_num)
    (d := 5/4) (by norm_num) (by ring) x
  rw [show (1:ℝ)/(2*(3/2)) = 1/3 by norm_num,show (1:ℝ)/(2*(5/4)) = 2/5 by norm_num,
    mul_div_cancel_right₀ _ hs.ne'] at hh
  rw [wide,hh]
  gcongr
  · exact (bell_pos _ _ (by linarith) _).le
  · exact div_le_self (by positivity) (Real.one_le_sqrt.mpr (by norm_num))

end StableHeat.Mix
