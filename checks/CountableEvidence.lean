import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

noncomputable section
namespace StableHeat.Restart
open Set MeasureTheory Filter ProbabilityTheory Function MeasurableSpace
open scoped ENNReal ProbabilityTheory
variable {Ω I Z : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [mZ : MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {P Q : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {B : Ω → I} {V : Ω → Z} {f : I → ℝ≥0∞} {g : Z → ℝ≥0∞}

omit [Nonempty Z] in
/-- A common exceptional set for all measurable sets of observations.
Only the first of the two families has to consist of finite measures. -/
lemma all_observations {ν : Measure I} {U V : I → Measure Z}
    [∀ i, IsFiniteMeasure (U i)]
    (he : ∀ E, MeasurableSet E → ∀ᵐ i ∂ν, U i E = V i E) :
    U =ᵐ[ν] V := by
  let D (s : Finset ℕ) : Set Z := ⋂ n ∈ s, natGeneratingSequence Z n
  have hm (s) : MeasurableSet (D s) :=
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => measurableSet_natGeneratingSequence n
  have hgen : mZ = generateFrom (range D) := by
    apply le_antisymm
    · refine (generateFrom_natGeneratingSequence Z).symm.le.trans (generateFrom_mono ?_)
      rintro _ ⟨n,rfl⟩
      exact ⟨{n},by simp [D]⟩
    · apply generateFrom_le
      rintro _ ⟨n,rfl⟩
      exact hm n
  have hpi : IsPiSystem (range D) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext z
    simp [D,or_imp,forall_and]
  filter_upwards [ae_all_iff.mpr (fun n => he (D n) (hm n)),he univ MeasurableSet.univ]
    with i hi hu
  apply ext_of_generate_finite _ hgen hpi _ hu
  rintro _ ⟨s,rfl⟩
  exact hi s

end StableHeat.Restart

#print axioms StableHeat.Restart.all_observations

