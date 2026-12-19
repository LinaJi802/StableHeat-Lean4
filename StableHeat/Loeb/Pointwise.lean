import StableHeat.Loeb.Conditional

/-! Transfer of arbitrary almost sure predicates, using measurable hulls of exceptional sets. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]


lemma points {R : ℕ → Ω → Prop} (h : ∀ n, ∀ᵐ ω ∂P, R n ω) :
    ∀ᵐ w ∂law P, ∀ᶠ n in L, R n (w.get n) := by
  let A := fun n => {ω | ¬ R n ω}
  have he (n) : P (toMeasurable P (A n)) = 0 := (measure_toMeasurable _).trans (ae_iff.mp (h n))
  have hu := ae_event (P := P) (A := fun n => (toMeasurable P (A n))ᶜ)
    (fun _ => (measurableSet_toMeasurable _ _).compl)
    (Eventually.of_forall fun n => ae_iff.mpr (by
      simpa only [mem_compl_iff,not_not,ofPred_mem_eq] using he n))
  exact hu.mono fun w hw => Eventually.mono hw fun n hn =>
    Classical.byContradiction fun h' => hn (subset_toMeasurable P (A n) h')

end StableHeat.Loeb
