import checks.EnvelopeCap

/-! Cost of the additional tilt in the ratio of two Laplace tests.
Here v, u are their two mark slopes, and x is the slope of the gap. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {u : ℝ}

def extraTilt (D v x u z : ℝ) :=
  exp (-(v*z))*boost D x z*(1-exp (-((u-v)*z)))

lemma extra_identity (D v x u z : ℝ) :
    extraTilt D v x u z = boost D x z*(exp (-(v*z))-exp (-(u*z))) := by
  rw [extraTilt,mul_comm _ (boost _ _ _),mul_assoc,mul_sub,mul_one,
    ← exp_add,show -(v*z) + -((u-v)*z) = -(u*z) by ring]

lemma extra_major (hD : 0 < D) (hx : 0 ≤ x) (he : v ≤ u) (hz : 0 ≤ z) :
    extraTilt D v x u z ∈ Icc 0 ((x/D)*diffExp v u z) := by
  have hw := boost_bound hD hx hz
  have hh := sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right he hz)))
  rw [extra_identity,diffExp,← mul_assoc]
  exact ⟨mul_nonneg hw.1 hh,mul_le_mul_of_nonneg_right hw.2 hh⟩

lemma extra_finite (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (he : v ≤ u) :
    Integrable (extraTilt D v x u) (nu a) ∧
      (∫ z, extraTilt D v x u z ∂nu a) ∈ Icc 0 ((x/D)*(a*(u^(a-1)-v^(a-1)))) := by
  have hh := (Levy.ae_pos a).mono fun _ hz => extra_major hD hx he hz.le
  obtain ⟨hi,heq⟩ := diff_int ha hv (hv.trans he)
  have hm : Measurable (extraTilt D v x u) := by unfold extraTilt boost; fun_prop
  have hj : Integrable (extraTilt D v x u) (nu a) := by
    refine (hi.const_mul (x/D)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hh] with z hz
    exact (Real.norm_of_nonneg hz.1).le.trans hz.2
  refine ⟨hj,integral_nonneg_of_ae (hh.mono fun _ hz => hz.1),?_⟩
  rw [← heq,← integral_const_mul]
  exact integral_mono_ae hj (hi.const_mul _) (hh.mono fun _ hz => hz.2)

theorem extra_site (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hy : 0 ≤ y)
    (hx : y ≤ x) (hv : 0 ≤ v) (hu : v ≤ u) (hc : u^(a-1)-v^(a-1) ≤ C) :
    let E := extraTilt D (base a y v) (offset a x y v) (base a y u)
    Integrable E (nu a) ∧ (∫ z, E z ∂nu a) ∈ Icc 0 (C/D*((x-y)*v)) := by
  have hn := root_nonneg a hy
  have hl := offset_nn (zero_lt_one.trans ha.1) hy hx hv
  have hk : base a y v ≤ base a y u := mul_le_mul_of_nonneg_right hu hn
  obtain ⟨hi,h₀,ht⟩ := extra_finite (v := base a y v) (u := base a y u) ha hD (mul_nonneg hv hn) hl hk
  refine ⟨hi,h₀,ht.trans ?_⟩
  rw [base,base,mul_rpow (hv.trans hu) hn,mul_rpow hv hn,← sub_mul,offset]
  have he := sub_nonneg.mpr (rpow_le_rpow hv hu (sub_nonneg.mpr ha.1.le))
  have hh := mul_le_mul (root_tangent ha.1 hy hx) hc he (sub_nonneg.mpr hx)
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ v*D⁻¹ by positivity)]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.extra_site
