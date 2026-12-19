import StableHeat.Mixing.Decay

/-! The Gaussian L² norm in physical coordinates and heat smoothing. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


/-- Squared Gaussian norm of the rescaled function
`z ↦ t^(l+1/2) f (√t*z) / (Z * exp (-z²/2))`, with radius D. -/
def Ball (l t : ℝ) (f : ℝ → ℝ) (D : ℝ) :=
  Integrable (fun x => f x ^ 2 / K t x) ∧
    (∫ x, f x ^ 2 / K t x) ≤ (D*t^(-l))^2

def coeff := √(√3/Form.Z^2)
lemma coeff_pos : 0 < coeff := by have := Form.Z_pos; unfold coeff; positivity

lemma K_simple (ht : 0 < t) : Integrable (K t) ∧ (∫ x, K t x) = 1 := by
  simpa only [sub_zero] using And.intro (K_integrable ht 0) (K_mass ht 0)

lemma wide_sq (l : ℝ) (ht : 0 < t) (x) :
    wide l t x ^ 2 / K t x = (coeff*t^(-l))^2 * K (3*t) x := by
  have hz := Form.Z_pos
  rw [wide,bell,amp_eq _ ht,K,K,div_pow (n := 2) x, sq_sqrt ht.le,coeff,
    mul_pow (√_), sq_sqrt (by positivity),sqrt_mul (by norm_num),
    mul_pow _ (exp _),sq (exp _),← exp_add,div_mul_eq_div_div,div_right_comm,mul_div_assoc,
    ← exp_sub,show -(1/3:ℝ)*(x^2/t) + -(1/3:ℝ)*(x^2/t) - -(x^2)/(2*t) =
      -(x^2)/(2*(3*t)) by ring]
  field_simp

lemma ball_of_bound (hf : Measurable f) (ht : 0 < t)
    (h : ∀ y, |f y| ≤ D * wide l t y) : Ball l t f (coeff*D) := by
  let C := (coeff*D*t^(-l))^2
  have hk := K_simple (show 0 < 3*t by positivity)
  have hn (x) : 0 ≤ f x ^ 2 / K t x := div_nonneg (sq_nonneg _) (K_pos ht _).le
  have hb (x) : f x ^ 2 / K t x ≤ C * K (3*t) x := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    rw [sq_abs,mul_pow] at h₁
    refine (div_le_div_of_nonneg_right h₁ (K_pos ht x).le).trans ?_
    rw [mul_div_assoc,wide_sq _ ht]
    unfold C
    exact le_of_eq (by ring)
  have hi : Integrable (fun x => f x ^ 2 / K t x) := by
    apply (hk.1.const_mul C).mono' (by
      have hm := slice K_meas t
      exact ((hf.pow_const (2:ℕ)).div hm).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
    exact hb x
  refine ⟨hi,(integral_mono hi (hk.1.const_mul C) hb).trans ?_⟩
  rw [integral_const_mul,hk.2,mul_one]

lemma kernel_sq (hs : 0 < s) (x y) :
    K (4*s-s) (y-x) ^ 2 * K s y ≤
      (Form.Z/√s*exp (-(x^2)/(12*s)))^2 * K (3*s) y := by
  have hz := Form.Z_pos
  have he : -((y-x)^2)/(2*(3*s)) + -((y-x)^2)/(2*(3*s)) + -(y^2)/(2*s) ≤
      -(x^2)/(12*s) + -(x^2)/(12*s) + -(y^2)/(2*(3*s)) := by
    field_simp
    nlinarith [sq_nonneg (x-2*y)]
  rw [show 4*s-s = 3*s by ring,K,K,K,mul_pow,mul_pow (Form.Z/√s),sq (exp _),sq (exp _),
    ← exp_add,← exp_add,mul_mul_mul_comm,mul_mul_mul_comm ((Form.Z / √s)^2),
    ← exp_add,← exp_add]
  apply mul_le_mul _ (exp_le_exp.mpr he) (exp_pos _).le (by positivity)
  rw [sq,sq,mul_assoc,mul_assoc (Form.Z/√s),mul_comm (Form.Z/√(3*s)) (Form.Z/√s)]
  gcongr
  linarith

def boost (l : ℝ) := 2*4^l*Form.Z
lemma boost_pos (l) : 0 < boost l := by have := Form.Z_pos; unfold boost; positivity

lemma boost_eq (l : ℝ) (hs : 0 < s) (x) :
    (Form.Z/√s*exp (-(x^2)/(12*s))) * s^(-l) = boost l * wide l (4*s) x := by
  rw [boost,wide,bell,amp_eq _ (by positivity),div_pow,sq_sqrt (by positivity),
    show -(1/3:ℝ)*(x^2/(4*s)) = -(x^2)/(12*s) by ring,
    mul_rpow (by norm_num) hs.le, sqrt_mul (by norm_num),show √(4:ℝ) = 2 by rw [← show (2:ℝ)^2=4 by norm_num,sqrt_sq (by norm_num)],
    rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
  field_simp

lemma CS_aux {k m w u B R : ℝ} (hm : 0 < m) 
    (he : k^2*m ≤ R^2*w) :
    (2*B*R) * (k*u) ≤ B^2 * (R^2*w) + R^2 * (u^2/m) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (sq_nonneg B)) le_rfl)
  field_simp
  nlinarith [sq_nonneg (B*k*m-R*u)]


lemma Ball.smooth (h : Ball l s f D) (hs : 0 < s) (hf : BB f) (hD : 0 < D) (x) :
    P (4*s-s) (fun y => |f y|) x ≤ boost l * D * wide l (4*s) x := by
  let B := D*s^(-l)
  let R := Form.Z/√s*exp (-(x^2)/(12*s))
  have hB : 0 < B := by unfold B; positivity
  have hR : 0 < R := by have := Form.Z_pos; unfold R; positivity
  have hp : 0 < 4*s-s := by linarith
  have hk := K_simple (show 0 < 3*s by positivity)
  have hi := integral_mono ((density_int hf.norm hp x).const_mul (2*B*R))
    (((hk.1.const_mul (R^2)).const_mul (B^2)).add (h.1.const_mul (R^2)))
    (fun y => by
      simp only [Pi.add_apply]
      simpa only [sq_abs] using CS_aux (B := B) (u := |f y|) (K_pos hs y) (kernel_sq hs x y))
  simp only [Pi.add_apply] at hi
  rw [integral_add ((hk.1.const_mul (R^2)).const_mul (B^2)) (h.1.const_mul (R^2)),
    integral_const_mul,integral_const_mul,integral_const_mul,hk.2,integral_const_mul] at hi
  rw [P_density hf.norm.meas hp]
  apply le_of_mul_le_mul_left _ (show 0 < 2*B*R by positivity)
  refine hi.trans ?_
  have he : boost l * D * wide l (4*s) x = R*B := by
    rw [mul_right_comm,← boost_eq l hs]; unfold B R; ring
  rw [he]
  have he' : (∫ y, f y ^ 2 / K s y) ≤ B^2 := h.2
  linarith only [mul_le_mul_of_nonneg_left he' (sq_nonneg R)]

lemma Frame.smooth (Q : Frame a) (hu : Killed s (4*s) (potential a) u) (hs : 0 < s)
    (hb : Ball (Lambda a) s (u s) D) (hD : 0 < D) (x) :
    |u (4*s) x| ≤ boost (Lambda a)*D*wide (Lambda a) (4*s) x := by
  have he : s ≤ 4*s := by linarith
  have hf := hu.seg.bb _ (left_mem_Icc.mpr he)
  exact (signed_upper hu hs he (Q.rate hs _) ⟨hf.norm,fun _ => abs_nonneg _⟩
    (fun _ => le_rfl) x).trans (hb.smooth hs hf hD x)

end StableHeat.Mix
