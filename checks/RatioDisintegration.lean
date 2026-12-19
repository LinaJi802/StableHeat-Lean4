import checks.CountableEvidence

noncomputable section
namespace StableHeat.Restart
open Set MeasureTheory Filter ProbabilityTheory Function MeasurableSpace
open scoped ENNReal ProbabilityTheory
variable {Ω I Z : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [mZ : MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {P Q : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {B : Ω → I} {V : Ω → Z} {f : I → ℝ≥0∞} {g : Z → ℝ≥0∞}

/-- A change of probability first on the observations, then on the
conditional law.  No strict positivity away from the new law is needed. -/
theorem conditional_ratio (hb : Measurable B) (hv : Measurable V)
    (hf : Measurable f) (hg : Measurable g) (hf' : ∀ i, f i ≠ ∞) (hg' : ∀ z, g z ≠ ∞)
    (hi : Q.map B = (P.map B).withDensity f)
    (hj : Q.map (fun w => (B w,V w)) =
      (P.map (fun w => (B w,V w))).withDensity (fun p => g p.2)) :
    ∀ᵐ i ∂Q.map B, condDistrib V B Q i =
      (condDistrib V B P i).withDensity (fun z => g z / f i) := by
  let κ := (condDistrib V B P).withDensity (fun _ => g)
  have : IsSFiniteKernel κ :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ z => hg' z)
  have hm : Measurable (uncurry (fun _ : I => g)) := hg.comp measurable_snd
  have hk : (P.map B) ⊗ₘ κ = (Q.map B) ⊗ₘ condDistrib V B Q := by
    rw [compProd_map_condDistrib hb.aemeasurable hv.aemeasurable,hj,
      Measure.compProd_withDensity hm,compProd_map_condDistrib hb.aemeasurable hv.aemeasurable]
  apply all_observations (U := fun i => condDistrib V B Q i)
  intro E hE
  have he : (fun i => κ i E) =ᵐ[P.map B] (fun i => f i * condDistrib V B Q i E) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe _ hE)
      (hf.mul (Kernel.measurable_coe _ hE))
    intro D hD _
    rw [← Measure.compProd_apply_prod hD hE,hk,Measure.compProd_apply_prod hD hE,
      hi,setLIntegral_withDensity_eq_setLIntegral_mul _ hf (Kernel.measurable_coe _ hE) hD]
  rw [hi,ae_withDensity_iff hf]
  filter_upwards [he] with i he hi'
  rw [Kernel.withDensity_apply _ hm,withDensity_apply _ hE] at he
  rw [withDensity_apply _ hE]
  simp only [div_eq_mul_inv,lintegral_mul_const _ hg,he]
  rw [mul_comm (f i),mul_assoc,ENNReal.mul_inv_cancel hi' (hf' _),mul_one]

end StableHeat.Restart

#print axioms StableHeat.Restart.conditional_ratio

