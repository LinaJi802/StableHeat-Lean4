import checks.PolishMeasures

noncomputable section
namespace StableHeat.Restart.Space
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open TopologicalSpace
open scoped BoundedContinuousFunction
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

lemma measurable_coordinates : Measurable (coordinates (E := E)) := by
  have hm : Measurable (fun μ : FiniteMeasure E => (μ.mass:ℝ)) := by
    have he : (fun μ : FiniteMeasure E => (μ.mass:ℝ)) =
        Loeb.readTest (1 : E →ᵇ ℝ) := by
      funext μ
      simp [Loeb.readTest,measureReal_def,← FiniteMeasure.ennreal_mass]
    rw [he]
    exact Loeb.meval _
  exact (Measurable.of_eval fun i => Loeb.meval (test i)).prodMk
    (hm.prodMk (Measurable.of_eval fun i => Loeb.meval (outside i)))

/-- The evaluation σ-field on finite measures agrees with the Borel
σ-field of weak convergence. -/
theorem state_borel : BorelSpace (FiniteMeasure E) := by
  constructor
  apply le_antisymm
  · have h : Measurable[borel (FiniteMeasure E)] (id : FiniteMeasure E → FiniteMeasure E) := by
      refine Loeb.measure_meas (m := borel (FiniteMeasure E)) (f := id) ?_
      intro f
      exact (FiniteMeasure.continuous_integral f).borel_measurable.mono le_rfl
        (le_of_eq BorelSpace.measurable_eq)
    exact fun _ hs => h hs
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    have he := (homeo E).isEmbedding.isInducing
    obtain ⟨t,ht,rfl⟩ := he.isOpen_iff.mp hs
    have hm : Measurable (homeo E) := measurable_coordinates.subtype_mk
    exact hm ht.measurableSet

scoped instance measuresBorel : BorelSpace (FiniteMeasure E) := state_borel
scoped instance measuresPolish : PolishSpace (FiniteMeasure E) := state_polish

theorem standard : StandardBorelSpace (FiniteMeasure E) := inferInstance

end StableHeat.Restart.Space

#print axioms StableHeat.Restart.Space.measurable_coordinates
#print axioms StableHeat.Restart.Space.state_borel
#print axioms StableHeat.Restart.Space.standard

