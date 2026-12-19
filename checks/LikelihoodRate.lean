import checks.QuadraticRate

/-! Likelihood drift, predictable variation of its logarithm, and predictable
variation of the driving stochastic integral, per unit of the log clock. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def entropyRate (D v x z : ℝ) :=
  exp (-(v*z)) * ((1+boost D x z)*ent (factor (8/9) (boost D x z)))
def variation (D v x z : ℝ) :=
  exp (-(v*z)) * ((1+(8/9)*boost D x z)*log (factor (8/9) (boost D x z))^2)
def driverRate (D v x z : ℝ) :=
  exp (-(v*z)) * ((1+boost D x z)*(factor (8/9) (boost D x z)-1)^2)

variable {K : Kernel}

lemma bound_full (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (hD : 0 < D)
    (hr : 0 ≤ r) (hm : Measurable (field a V f g K))
    (h : ∀ v x z : ℝ, 0 ≤ x → 0 ≤ z → K v x z ∈ Icc 0 (density D v x z / C)) :
    regular a V f g K ∧ full a r V f g K ∈ Icc 0 (J a D r V f g / C) := by
  have hi := cost_regular S ha hv hD
  have he : ∀ᵐ q ∂marks a, field a V f g K q ∈ Icc 0 (field a V f g (density D) q / C) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae S.order,
      Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with q hy hz
    exact h _ _ _ (dx_nn S ha hv hy) hz.le
  unfold regular at hi
  have hj := (hi.div_const C).mono' hm.aestronglyMeasurable
    (he.mono fun _ hh => (Real.norm_of_nonneg hh.1).le.trans hh.2)
  refine ⟨hj,mul_nonneg hr (integral_nonneg_of_ae (he.mono fun _ hh => hh.1)),?_⟩
  have ht := integral_mono_ae hj (hi.div_const C) (he.mono fun _ hh => hh.2)
  rw [integral_div] at ht
  rw [← full_cost S ha hv hD,full,full,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht hr

theorem likelihood_rates (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (hr : 0 ≤ r) :
    (regular a V f g (entropyRate D) ∧
      full a r V f g (entropyRate D) ∈ Icc 0 (J a D r V f g / 144)) ∧
    (regular a V f g (variation D) ∧
      full a r V f g (variation D) ∈ Icc 0 (J a D r V f g / 64)) ∧
    (regular a V f g (driverRate D) ∧
      full a r V f g (driverRate D) = (1-8/9)^2 * J a D r V f g) := by
  refine ⟨bound_full S ha hv hD hr (mark_field S hv a ?_) ?_,
    bound_full S ha hv hD hr (mark_field S hv a ?_) ?_,?_⟩
  · unfold entropyRate ent factor boost; fun_prop
  · intro v x z hx hz
    have he := (likelihood (boost_bound hD hx hz).1).1
    rw [entropyRate,density,mul_div_assoc]
    exact ⟨mul_nonneg (exp_pos _).le he.1, mul_le_mul_of_nonneg_left he.2 (exp_pos _).le⟩
  · unfold variation factor boost; fun_prop
  · intro v x z hx hz
    have hq := (boost_bound hD hx hz).1
    rw [variation,density,mul_div_assoc]
    exact ⟨by positivity,mul_le_mul_of_nonneg_left (likelihood hq).2 (exp_pos _).le⟩
  · have hi := cost_regular S ha hv hD
    have he : field a V f g (driverRate D) =ᵐ[marks a]
        fun q => (1-8/9)^2 * field a V f g (density D) q := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae S.order,
        Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with q hy hz
      have hq := (boost_bound hD (dx_nn S ha hv hy) hz.le).1
      simp only [field,driverRate,density]
      rw [show ∀ t : ℝ, (t-1)^2 = (1-t)^2 by intro t; ring,factor_sq hq,mul_left_comm]
    unfold regular at hi
    refine ⟨(hi.const_mul _).congr he.symm,?_⟩
    rw [← full_cost S ha hv hD,full,full,integral_congr_ae he,integral_const_mul,mul_left_comm]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.likelihood_rates

