import checks.ScreenEndpoints

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}



lemma screen_uc (hh : 0 < h) (a L ξ) : UniformContinuous (screenTest a L h ξ) := by
  have h₀ := (Cut.gaussian_uc (h := h/2) (by positivity)).comp
    (uniformContinuous_id.sub (uniformContinuous_const (b := ξ)))
  have he : screenTest a L h ξ = (L*h^(-p a)) •
      ((fun y : ℝ => exp (-(1/64)*(y/√(h/2))^2)) ∘ (fun x => x - ξ)) := by
    funext y
    simp only [screenTest,window,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    rw [div_pow,div_pow,sq_sqrt hh.le,sq_sqrt (by positivity : 0 ≤ h/2)]
    ring_nf
  rw [he]
  exact h₀.const_smul _

lemma smooth_measure (hf : Data f) (μ : State) (s : ℝ) :
    eval μ (Heat.P s f) = ∫ z, Mix.obs μ (-(√s*z)) f ∂Form.m := by
  obtain ⟨C,hC⟩ := hf.bound
  have hm : Measurable (fun q : ℝ × ℝ => f (q.1 + √s*q.2)) :=
    hf.meas.comp (by fun_prop)
  have hi : Integrable (Function.uncurry fun x z => f (x + √s*z))
      ((μ : Measure ℝ).prod Form.m) :=
    .of_bound hm.aestronglyMeasurable C (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]; exact hC _)
  unfold eval Heat.P
  rw [integral_integral_swap hi]
  simp only [Mix.obs,Mix.center,eval,sub_neg_eq_add]

lemma smooth_obs_meas (hf : Data f) (μ : State) (s : ℝ) :
    Measurable (fun z => Mix.obs μ (-(√s*z)) f) := by
  apply param_integral
  exact hf.meas.comp (show Measurable (fun q : ℝ × ℝ => q.2 - -(√s*q.1)) by fun_prop)

lemma center_bound (hf : Data f) (hb : ∀ y, |f y| ≤ C) (μ : State) (x) :
    ‖Mix.obs μ x f‖ ≤ C * mass μ := by
  unfold Mix.obs
  rw [Real.norm_eq_abs,abs_of_nonneg (eval_nn μ (Mix.center_data hf x).nn),← eval_one,← eval_scale]
  simp only [mul_one]
  exact integral_mono (Mix.center_data hf x).toBB.integrable (integrable_const _)
    (fun y => (le_abs_self _).trans (hb (y-x)))

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.screen_uc
#print axioms StableHeat.Growth.Dyadic.smooth_measure
#print axioms StableHeat.Growth.Dyadic.smooth_obs_meas
#print axioms StableHeat.Growth.Dyadic.center_bound

