import checks.PredictableL1

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat Function SPDE Poisson Joint
open scoped ENNReal NNReal
variable {a s t : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {F G : Poisson.Field Ω}
  {D E : ℕ → Poisson.Field Ω} {W : Ω → ℝ}

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma intensity_limit (hd : ∀ n, Measurable (uncurry (D n)))
    (he : ∀ n, Measurable (uncurry (E n)))
    (hb : ∀ n, dev (P.prod (intensity a)) (uncurry (D n)) (uncurry (E n)) ≤ dime n) :
    ∀ᵐ w ∂P, Tendsto (fun n => (dev (intensity a) (D n w) (E n w)).toReal) atTop (𝓝 0) := by
  have hm n : Measurable (fun q => ‖uncurry (D n) q - uncurry (E n) q‖ₑ) :=
    ((hd n).sub (he n)).eNorm
  exact (ae_total_small (A := fun n w => dev (intensity a) (D n w) (E n w))
    (fun n => (hm n).lintegral_prod_right'.aemeasurable)
    (fun n => (lintegral_prod _ (hm n).aemeasurable).symm.trans_le (hb n))).mono
      fun _ h => h.2

lemma counting_limit (N : Noise a P ℱ) (hd : ∀ n, Known ℱ (D n))
    (he : ∀ n, Known ℱ (E n))
    (hb : ∀ n, dev (P.prod (intensity a)) (uncurry (D n)) (uncurry (E n)) ≤ dime n) :
    ∀ᵐ w ∂P, Tendsto (fun n => (dev (N.N w) (D n w) (E n w)).toReal) atTop (𝓝 0) := by
  let _ := predict ℱ
  have hm n : Measurable (fun q => ‖uncurry (D n) q - uncurry (E n) q‖ₑ) :=
    (Measurable.sub (hd n) (he n)).eNorm
  exact (ae_total_small (A := fun n w => dev (N.N w) (D n w) (E n w))
    (fun n => (N.compensation (hm n)).1)
    (fun n => (N.compensation (hm n)).2.trans_le (hb n))).mono fun _ h => h.2

lemma integral_error {S : Type*} [MeasurableSpace S] {ν : Measure S} {f g : S → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    |(∫ x, f x ∂ν) - ∫ x, g x ∂ν| ≤ (dev ν f g).toReal := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  simpa only [dev,Real.norm_eq_abs,Real.eNorm_eq_ofReal_abs] using
    (norm_integral_le_lintegral_norm (μ := ν) (fun x => f x - g x))

end StableHeat.Restart

#print axioms StableHeat.Restart.intensity_limit
#print axioms StableHeat.Restart.counting_limit
#print axioms StableHeat.Restart.integral_error

