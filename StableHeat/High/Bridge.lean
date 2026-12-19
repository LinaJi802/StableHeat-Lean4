import StableHeat.High.Moments

/-! The two heat kernel inequality in equation u:source. -/
noncomputable section
namespace StableHeat.Jump
open Set Real Filter Topology MeasureTheory SPDE Heat Bands
variable {h δ B a : ℝ}

lemma heat_pair (hh : 0 < h) (x y z) :
    heatTest h x y * heatTest h x z ≤
      (√6 * heatTest (2*h) x y) * heatTest (3*h) y z := by
  have he : -((y-x)^2)/(2*h) + -((z-x)^2)/(2*h) ≤
      -((y-x)^2)/(2*(2*h)) + -((z-y)^2)/(2*(3*h)) := by
    field_simp
    linarith only [sq_nonneg ((y-x)+2*(z-x))]
  have hs : √(6:ℝ) = √2*√3 := by rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hc : Form.Z / √h * (Form.Z / √h) = √6*(Form.Z / √(2*h))*(Form.Z/√(3*h)) := by
    rw [hs,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
  rw [heatTest,heatTest,heatTest,heatTest,K,K,K,K,
    mul_mul_mul_comm,← mul_assoc (√6),mul_mul_mul_comm (√6 * _),← hc,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (mul_self_nonneg _)

lemma test_pair (hh : 0 < h) (x y) (μ : State) :
    heatTest h x y * M h x μ ≤ (√6*heatTest (2*h) x y) * M (3*h) y μ := by
  rw [M,M,eval,eval,← integral_const_mul,← integral_const_mul]
  exact integral_mono ((heatTest_data hh x).integrable.const_mul _)
    ((heatTest_data (by positivity : 0 < 3*h) y).integrable.const_mul _) (heat_pair hh x y)

lemma amount_pair {Ω : Type*} (X Y : Path Ω) (s : ℝ) (hh : 0 < h) (x y) (ω : Ω) :
    heatTest h x y * amount X Y s h x ω ≤
      (√6*heatTest (2*h) x y) * amount X Y s (3*h) y ω := by
  rw [amount,amount,mul_add,mul_add]
  exact add_le_add (test_pair hh _ _ _) (test_pair hh _ _ _)

def screen (a δ B x w : ℝ) := if B ≤ x then dust a δ w else 0

lemma screen_nn (a B x) {w} (hd : 0 ≤ δ) (hw : 0 ≤ w) : 0 ≤ screen a δ B x w := by
  unfold screen; split
  · exact dust_nn _ hd hw
  · exact le_rfl

lemma screen_bound (ha : 1 < a) (hd : 0 < δ) (hb : δ ≤ B) {k l s t w : ℝ}
    (hk : 0 ≤ k) (hl : 0 ≤ l) (ht : 0 ≤ t) (hw : 0 ≤ w) (hh : k*s ≤ l*t) :
    k * screen a δ B s w ≤ (l/B)*(trim a δ B w*t) + (k*δ^a)*high (1-a) B w := by
  have hp := hd.trans_le hb
  have hn := trim_nn a B hd.le hw
  have hv := high_nn hp.le (1-a) w
  rw [screen]
  split
  next h =>
    rw [dust_split ha hd hb,mul_add,← mul_assoc k (δ^a)]
    apply add_le_add_left
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h hk).trans hh) hn]
  next => rw [mul_zero]; positivity

end StableHeat.Jump
