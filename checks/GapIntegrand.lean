import checks.GapBounds

/-! Pointwise and Lévy-integrated estimates for (4.6).
Here v is the coefficient of the background jump and x is the coefficient
of the difference jump, before multiplication by the mark z. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

def boost (D x z : ℝ) := (1-exp (-(x*z)))/(exp D-1)
def quadratic (w : ℝ) := w^2/(1+w)
def density (D v x z : ℝ) := exp (-(v*z)) * quadratic (boost D x z)
def costRate (a D v x : ℝ) := ∫ z, density D v x z ∂nu a

/-- The multiplicative jump of G, including the contribution from the old mass. -/
lemma multiplier (hD : 0 < D) (v x z y : ℝ) :
    exp (-(y+v*z))*(1-exp (-(D+x*z))) =
      exp (-y)*(1-exp (-D)) * (exp (-(v*z))*(1+boost D x z)) := by
  have he : 0 < exp D - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hD)
  rw [boost,neg_add,neg_add,exp_add,exp_add,exp_neg D]
  field_simp
  ring

lemma boost_bound (hD : 0 < D) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    boost D x z ∈ Icc 0 (x/D*z) := by
  have he : D ≤ exp D-1 := by linarith only [add_one_le_exp D]
  have hg := jump_small (mul_nonneg hx hz)
  rw [boost,div_mul_eq_mul_div]
  exact ⟨div_nonneg hg.1 (hD.le.trans he),
    (div_le_div_of_nonneg_left hg.1 hD he).trans (div_le_div_of_nonneg_right hg.2 hD.le)⟩

lemma boost_lower (hD : 0 < D) (hu : D ≤ 1) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    Growth.weight (1/D) x z ≤ exp 1 * boost D x z := by
  have he : exp D - 1 ≤ exp 1*D := by
    have ht := mul_le_mul_of_nonneg_left (jump_small hD.le).2 (exp_pos D).le
    rw [mul_sub,mul_one,← exp_add,add_neg_cancel,exp_zero] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) hD.le)
  have hh := sub_pos.mpr (one_lt_exp_iff.mpr hD)
  rw [Growth.weight,boost,one_div,← div_eq_inv_mul,← mul_div_assoc,div_le_div_iff₀ hD hh]
  linarith only [mul_le_mul_of_nonneg_left he (jump_small (mul_nonneg hx hz)).1]

lemma quad_cost (hw : 0 ≤ w) : quadratic w ≤ Jet.cost w ∧ Jet.cost w ≤ 2*quadratic w := by
  have hp : 0 < 1+w := by positivity
  rw [quadratic,Jet.cost,Jet.cap,← mul_div_assoc,div_le_iff₀ hp,le_div_iff₀ hp]
  rcases le_total 1 w with h|h
  · rw [min_eq_left h]
    constructor <;> nlinarith
  · rw [min_eq_right h]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg w)]

lemma quad_nn (hw : 0 ≤ w) : 0 ≤ quadratic w := div_nonneg (sq_nonneg _) (by positivity)

lemma density_bound (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    density D v x z ∈ Icc 0 (16*κ (x/D*z)) := by
  have hb := boost_bound hD hx hz
  have hq := quad_nn hb.1
  rw [density]
  exact ⟨mul_nonneg (exp_pos _).le hq,
    (mul_le_of_le_one_left hq (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv hz)))).trans
      ((quad_cost hb.1).1.trans ((Jet.cost_mono hb.1 hb.2).trans (Ito.cost_κ (hb.1.trans hb.2))))⟩

lemma density_int (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Integrable (density D v x) (nu a) := by
  have hm : Measurable (density D v x) := by unfold density quadratic boost; fun_prop
  refine ((Ito.κ_int ha (div_nonneg hx hD.le)).const_mul 16).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Levy.ae_pos a] with z hz
  have hh := density_bound hD hv hx hz.le
  rw [Real.norm_eq_abs,abs_of_nonneg hh.1]; exact hh.2

lemma rate_bound (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    costRate a D v x ∈ Icc 0 (16 * (x/D)^a) := by
  have hh := (Levy.ae_pos a).mono fun _ hz => density_bound hD hv hx hz.le
  rw [costRate]
  refine ⟨integral_nonneg_of_ae (hh.mono fun _ h => h.1),
    (integral_mono_ae (density_int ha hD hv hx)
      ((Ito.κ_int ha (div_nonneg hx hD.le)).const_mul 16) (hh.mono fun _ h => h.2)).trans_eq ?_⟩
  rw [integral_const_mul]
  exact congrArg (fun m : ℝ => 16*m) (Levy.laplace ha (div_nonneg hx hD.le))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.multiplier
#print axioms StableHeat.Growth.Sampling.rate_bound

