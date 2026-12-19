import checks.JointTesting

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {ι : Type*} {l' : Filter ι} {U : ι → State} {v₀ : ι → ℝ}
  {F : ℝ → ℝ → ℝ} {B : ℝ}

/-- Joint convergence of bounded continuous tests with changing finite law.
At zero mass a direct bound avoids normalization. -/
theorem joint_test (hc : Continuous (Function.uncurry F)) (hb : ∀ t x, |F t x| ≤ B)
    (hu : Tendsto U l' (𝓝 μ)) (hv : Tendsto v₀ l' (𝓝 s)) :
    Tendsto (fun i => eval (U i) (F (v₀ i))) l' (𝓝 (eval μ (F s))) := by
  have hm : Tendsto (fun i => mass (U i)) l' (𝓝 (mass μ)) := (mass_cont.tendsto _).comp hu
  by_cases h : μ = 0
  · rw [h,show eval 0 (F s) = 0 by simp [eval]]
    apply squeeze_zero_norm (a := fun i => B * mass (U i))
    · exact fun i => (Real.norm_eq_abs _).trans_le (bound_eval _ (hb _))
    simpa only [h,show mass 0 = 0 by simp [mass],mul_zero] using hm.const_mul B
  let f := BoundedContinuousFunction.mkOfBound ⟨Function.uncurry F,hc⟩ (B+B) fun x y => by
    change dist (F x.1 x.2) (F y.1 y.2) ≤ B+B
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))
  have hd := (continuous_diracProba.tendsto s).comp hv
  have hp := FiniteMeasure.tendsto_normalize_of_tendsto hu h
  have hw : Tendsto (fun i => (diracProba (v₀ i)).prod (U i).normalize)
      l' (𝓝 ((diracProba s).prod μ.normalize)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hd.prodMk_nhds hp)
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f
  change Tendsto (fun i => ∫ p, Function.uncurry F p
    ∂((diracProba (v₀ i)).prod (U i).normalize : Measure (ℝ × ℝ))) l'
    (𝓝 (∫ p, Function.uncurry F p ∂((diracProba s).prod μ.normalize : Measure (ℝ × ℝ)))) at ht
  simp only [dirac_product hc hb] at ht
  simp only [normalize_eval]
  exact hm.mul ht

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.joint_test

