import StableHeat.Motion.Step

/-! A minorization uniform in the dyadic time scale. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


lemma density_int (hf : BB f) (ht : 0 < t) (x) :
    Integrable (fun y => K t (y-x) * f y) := by
  obtain ⟨C,hc⟩ := hf.bound
  have hm := (K_bb ht x).meas.mul hf.meas
  apply ((K_integrable ht x).mul_const C).mono' hm.aestronglyMeasurable
  filter_upwards with y
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (K_pos ht _)]
  exact mul_le_mul_of_nonneg_left (hc y) (K_pos ht _).le

def minor (R : ℝ) := (√((1:ℝ)/2)) * exp (-(2*R^2))

lemma minor_pos (R) : 0 < minor R := by unfold minor; positivity

lemma minor_kernel (hs : 0 < s) (hx : |x/√(2*s)| ≤ C) (y) :
    minor C * K (s/2) y ≤ K s (y-x) := by
  have he : (x/√(2*s))^2 ≤ C^2 := by nlinarith [sq_abs (x/√(2*s)),abs_nonneg (x/√(2*s))]
  rw [div_pow,sq_sqrt (by positivity),div_le_iff₀ (by positivity : 0 < 2*s)] at he
  have hh : -(2*C^2) + -(y^2)/(2*(s/2)) ≤ -((y-x)^2)/(2*s) := by
    field_simp
    nlinarith [sq_nonneg (x+y)]
  rw [minor,K,K,show s/2 = 1/2*s by ring,sqrt_mul (by norm_num),show (1:ℝ)/2*s = s/2 by ring]
  calc
    _ = Form.Z/√s * exp (-(2*C^2) + -(y^2)/(2*(s/2))) := by rw [exp_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh)
      (div_nonneg Form.Z_pos.le (sqrt_nonneg _))

lemma minor_heat (hs : 0 < s) (hx : |x/√(2*s)| ≤ C) (hf : Data f) :
    minor C * P (s/2) f 0 ≤ P (2*s-s) f x := by
  have hp : 0 < s/2 := by positivity
  rw [P_density hf.meas hp,show 2*s-s = s by ring,P_density hf.meas hs,← integral_const_mul]
  apply integral_mono ((density_int hf.toBB hp 0).const_mul _) (density_int hf.toBB hs _)
  intro y
  simp only [sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (minor_kernel hs hx y) (hf.nn _)

namespace Frame
variable (Q : Frame a)

lemma sample (hs : 0 < s) :
    (3/2:ℝ)^Lambda a * amp (Lambda a) (2*s) ≤ Q.B * P (s/2) (Q.H s) 0 := by
  have hb := P_mono (bell_bb (Lambda a) (d := 1/2) (by norm_num) hs) ((Q.bb hs).scale Q.B)
    (Q.thin_H hs) (s/2) 0
  rw [P_scale] at hb
  refine le_trans ?_ hb
  have hh := heat_bell (Lambda a) hs (t := 3/2*s) (by linarith)
    zero_lt_one zero_lt_one (by ring) 0
  rw [show 3/2*s-s = s/2 by ring,mul_div_cancel_right₀ _ hs.ne',sqrt_one,
    div_one,mul_one,mul_one] at hh
  rw [hh,bell]
  simp only [zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) (by linarith)
    (by linarith [Q.lam])) (by positivity)

lemma minorization (R : ℝ) :
    ∃ k > 0, ∀ s > 0, ∀ D ≥ 0, ∀ f, Data f → D * P (s/2) (Q.H s) 0 ≤ P (s/2) f 0 →
      ∀ x, |x/√(2*s)| ≤ R →
        k * D * Q.H (2*s) x ≤ exp (-(StableHeat.W a 0)) * P (2*s-s) f x := by
  let E := exp (-(StableHeat.W a 0))
  let B := (3/2:ℝ)^Lambda a
  have hE : 0 < E := exp_pos _
  have hB : 0 < B := by unfold B; positivity
  have hA := Q.a_pos
  have hb := Q.b_pos
  have hm := minor_pos R
  refine ⟨E*minor R * B / (Q.A*Q.B),by positivity,?_⟩
  intro s hs D hD f hf he x hx
  have hh : B * Q.H (2*s) x ≤ Q.A * Q.B * P (s/2) (Q.H s) 0 := by
    linarith only [mul_le_mul_of_nonneg_left (Q.sample hs) hA.le,
      mul_le_mul_of_nonneg_left (Q.H_le (by positivity : 0 < 2*s) x) hB.le,
      show B = (3/2:ℝ)^Lambda a from rfl]
  have hl : E * (minor R * (D * P (s/2) (Q.H s) 0)) ≤ E * P (2*s-s) f x :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he hm.le).trans
      (minor_heat hs hx hf)) hE.le
  refine le_trans ?_ hl
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_pos hE hm).le hD)]

end Frame
end StableHeat.Mix
