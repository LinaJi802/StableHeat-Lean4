import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Independence.Basic

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

open ProbabilityTheory Function
open scoped ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I J K Z : Type*} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace K]
  [MeasurableSpace Z] [StandardBorelSpace J] [StandardBorelSpace K]
  [StandardBorelSpace Z] [Nonempty J] [Nonempty K] [Nonempty Z]
  {B : Ω → I} {V : Ω → J} {W : Ω → K} {U : Ω → Z}

/-- If the future is independent of the two observations together,
conditioning on the first observation leaves the law of the future
unchanged and independent of the second observation. -/
theorem split_conditional (hb : Measurable B) (hv : Measurable V) (hw : Measurable W)
    (hi : IndepFun (fun w => (B w,V w)) W P) :
    condDistrib (fun w => (V w,W w)) B P =ᵐ[P.map B]
      (condDistrib V B P) ×ₖ (Kernel.const I (P.map W)) := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hb.aemeasurable
    (hv.prodMk hw).aemeasurable ?_
  apply Measure.ext_prod₃
  intro A D E hA hD hE
  rw [Measure.map_apply (hb.prodMk (hv.prodMk hw)) (hA.prod (hD.prod hE)),
    Measure.compProd_apply_prod hA (hD.prod hE)]
  simp only [Kernel.prod_apply_prod,Kernel.const_apply]
  rw [lintegral_mul_const _ (Kernel.measurable_coe _ hD),
    ←Measure.compProd_apply_prod hA hD,
    compProd_map_condDistrib hb.aemeasurable hv.aemeasurable,
    Measure.map_apply (hb.prodMk hv) (hA.prod hD),Measure.map_apply hw hE]
  simpa only [mk_preimage_prod,inter_assoc] using!
    hi.measure_inter_preimage_eq_mul (A ×ˢ D) E (hA.prod hD) hE

theorem conditional_pair {j : Z → J} {k : Z → K}
    (hb : Measurable B) (hu : Measurable U) (hj : Measurable j) (hk : Measurable k)
    (hi : IndepFun (fun w => (B w,j (U w))) (k ∘ U) P) :
    ∀ᵐ i ∂P.map B, let Q := condDistrib U B P i
    Q.map (fun z => (j z,k z)) = (Q.map j).prod (P.map (k ∘ U)) := by
  filter_upwards [split_conditional hb (hj.comp hu) (hk.comp hu) hi,
    condDistrib_comp (μ := P) hb.aemeasurable hu.aemeasurable (hj.prodMk hk),
    condDistrib_comp (μ := P) hb.aemeasurable hu.aemeasurable hj] with i h h₁ h₂
  simp only [Kernel.map_apply _ (hj.prodMk hk),Kernel.map_apply _ hj] at h₁ h₂
  rw [Kernel.prod_apply,Kernel.const_apply,h₂] at h
  exact h₁.symm.trans h

end StableHeat.Restart

#print axioms StableHeat.Restart.split_conditional
#print axioms StableHeat.Restart.conditional_pair

