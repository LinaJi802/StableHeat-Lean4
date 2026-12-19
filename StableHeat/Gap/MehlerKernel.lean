import StableHeat.Gap.Mehler

/-! Differentiating the Mehler kernel on Gaussian L². -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


open Heat

def ratio (q b x y : ℝ) := 1/√b * exp (x^2/2-(q*y-x)^2/(2*b))
def slope (q b x y : ℝ) := q*(y-q*x)/b * ratio q b x y

lemma ratio_nn (q b x y) : 0 ≤ ratio q b x y := by unfold ratio; positivity

lemma ratio_bd (q y) (hb : 0 < b) (hx : |x| ≤ R) :
    ratio q b x y ≤ 1/√b * exp (R^2/2) := by
  have h₁ : x^2 ≤ R^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have h₂ : 0 ≤ (q*y-x)^2/(2*b) := by positivity
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

lemma ratio_pdf (hb : 0 < b) (he : q^2 + b = 1) (x y) :
    Z * (weight y * ratio q b x y) = K b (y-q*x) := by
  have e : -(y^2)/2 + (x^2/2-(q*y-x)^2/(2*b)) = -((y-q*x)^2)/(2*b) := by
    field_simp
    linear_combination (x^2-y^2)*he
  rw [weight,ratio,K,mul_left_comm (exp _),← exp_add,e]
  ring

lemma ratio_int (hb : 0 < b) (he : q^2+b = 1) (hf : Measurable f) (x : ℝ) :
    (∫ y, ratio q b x y * f y ∂m) = avg q b f x := by
  rw [avg,P_density hf hb,gaussian_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc (weight y),← mul_assoc Z,ratio_pdf hb he]

lemma ratio_deriv (hb : 0 < b) (he : q^2+b = 1) (x y) :
    HasDerivAt (fun z => ratio q b z y) (slope q b x y) x := by
  apply ((((((hasDerivAt_id' x).pow 2).div_const 2).sub
    ((((hasDerivAt_id' x).const_sub (q*y)).pow 2).div_const (2*b))).exp).const_mul
      (1/√b)).congr_deriv
  simp only [slope,ratio,Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,show 2-1=(1:ℕ) by rfl,pow_one]
  have e : (2*x*1/2 - 2*(q*y-x)*(-1)/(2*b)) = q*(y-q*x)/b := by
    field_simp
    linear_combination x*he
  rw [e]; ring

lemma slope_int (hb : 0 < b) (he : q^2+b = 1) (hf : Measurable f) (x : ℝ) :
    (∫ y, slope q b x y * f y ∂m) = q/√b * first q b f x := by
  let F (y : ℝ) := q*(y-q*x)/b * f y
  have h (y) : slope q b x y * f y = ratio q b x y * F y := by unfold F slope; ring
  simp_rw [h]
  rw [ratio_int hb he (by unfold F; fun_prop),avg,P,first,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hp := sqrt_pos_of_pos hb
  unfold F
  field_simp
  linear_combination q * y * f (q*x + √b*y) * sq_sqrt hb.le

def major (q b R : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  |q|/b * (1/√b * exp (R^2/2)) * ((|y| + |q| *R)*|f y|)

lemma major_int (hf : MemLp f 2 m) (q b R) : Integrable (major q b R f) m := by
  have h := ((prod_int linear_mem hf).norm.add
    ((hf.integrable (by norm_num)).norm.const_mul (|q| *R))).const_mul (|q|/b * (1/√b * exp (R^2/2)))
  unfold major
  simpa only [Pi.add_apply,norm_mul,Real.norm_eq_abs,add_mul] using! h

lemma major_bd (hb : 0 < b) (hx : |x| ≤ R) (q : ℝ) (f : ℝ → ℝ) (y) :
    ‖slope q b x y * f y‖ ≤ major q b R f y := by
  have h : |y-q*x| ≤ |y| + |q| *R :=
    (abs_sub y (q*x)).trans (by rw [abs_mul]; gcongr)
  rw [slope,Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_mul,abs_of_pos hb,
    abs_of_nonneg (ratio_nn _ _ _ _),major]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg q)) hb.le)
    (ratio_bd q y hb hx) (ratio_nn _ _ _ _) (div_nonneg
      (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans h)) hb.le)) (abs_nonneg _))
  exact le_of_eq (by ring)

end StableHeat.Gap

