import checks.PinnedLaw

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}

/-- The normalized difference as an actual probability measure at a point
where the two states are ordered and the capital is strictly positive. -/
def excessLaw (μ η : State) : Measure ℝ :=
  (ENNReal.ofReal (mass μ - mass η))⁻¹ • ((μ : Measure ℝ) - (η : Measure ℝ))

lemma excessLaw_prob (ho : (η : Measure ℝ) ≤ μ) (hp : 0 < mass μ - mass η) :
    IsProbabilityMeasure (excessLaw μ η) := by
  let D := (μ : Measure ℝ) - (η : Measure ℝ)
  have he : difference μ η (fun _ => (1:ℝ)) = mass μ - mass η := by simp [difference]
  rw [difference_integral ho (BB.const 1),integral_const,smul_eq_mul,mul_one] at he
  have hd : ENNReal.ofReal (mass μ - mass η) = D univ := by
    rw [← he,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  constructor
  rw [excessLaw,smul_apply,smul_eq_mul,← hd,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

omit m in
lemma normalized_eq (X Y : Path Ω) (F : ℝ → ℝ≥0∞) (t w) :
    normalizedPositive X Y F t w =
      ∫⁻ y, F y ∂excessLaw (X t w) (Y t w) := by
  rw [excessLaw,lintegral_smul_measure,smul_eq_mul,normalizedPositive,ENNReal.div_eq_inv_mul]
  rfl

lemma square_jensen {ν : Measure ℝ} [IsProbabilityMeasure ν] (hf : Integrable f ν)
    (hg : Integrable (fun x => f x ^ 2) ν) :
    (∫ x, f x ∂ν)^2 ≤ ∫ x, f x^2 ∂ν := by
  let z := ∫ x, f x ∂ν
  have h : (∫ y, 2*z * f y - z^2 ∂ν) ≤ ∫ y, f y^2 ∂ν :=
    integral_mono ((hf.const_mul _).sub (integrable_const _)) hg
      (fun y => by nlinarith only [sq_nonneg (f y-z)])
  rw [integral_sub (hf.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  dsimp only [z] at h
  linarith only [h]

lemma square_fourth {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hs : (∫⁻ y, sqMark ξ y ∂ν) ≠ ∞) (hf : (∫⁻ y, fourthMark ξ y ∂ν) ≠ ∞) :
    (∫⁻ y, sqMark ξ y ∂ν).toReal^2 ≤ (∫⁻ y, fourthMark ξ y ∂ν).toReal := by
  let f := fun y => (y-ξ)^2
  have hm : Measurable f := by unfold f;fun_prop
  have hn : 0 ≤ᵐ[ν] f := ae_of_all _ fun _ => sq_nonneg _
  have he : fourthMark ξ = fun y => ENNReal.ofReal (f y ^ 2) := by
    funext y
    rw [fourthMark,show (4:ℕ)=2*2 by rfl,pow_mul]
  rw [he] at hf ⊢
  have hg : Measurable (fun y => f y ^ 2) := by fun_prop
  have hk : 0 ≤ᵐ[ν] (fun y => f y ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  have h := square_jensen ((lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp hs)
    ((lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hk).mp hf)
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hk hg.aestronglyMeasurable] at h
  exact h

end StableHeat.Growth

#print axioms StableHeat.Growth.excessLaw_prob
#print axioms StableHeat.Growth.square_fourth

