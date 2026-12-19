import checks.HorizonSolution
import StableHeat.Recode.Split

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
open scoped BoundedContinuousFunction Classical
variable {Ω Δ E D : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  {P : Measure Ω} {Q : Measure Δ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → D} {Y : E → Measure StableHeat.Mark} {C C' : Set (Measure StableHeat.Mark)}
  {τ : Measure (Measure StableHeat.Mark)} {s t : ℝ}

def markEvent (C : Set (Measure StableHeat.Mark)) (ν : Measure StableHeat.Mark) :=
  if ν ∈ C then true else false

lemma markEvent_meas (hc : MeasurableSet C) : Measurable (markEvent C) :=
  Measurable.ite hc measurable_const measurable_const

def chooseTest (f : D →ᵇ ℝ) : (D × Bool) →ᵇ ℝ := by
  refine BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => if z.2 then f z.1 else 0) ?_ ‖f‖ ?_
  · apply continuous_prod_of_discrete_right.mpr
    intro b
    cases b
    · exact continuous_const
    · exact f.continuous
  · intro z
    dsimp
    split
    · exact f.norm_coe_le_norm _
    · rw [abs_zero]; exact norm_nonneg _

omit [TopologicalSpace E] [OpensMeasurableSpace E] in
lemma chooseTest_integral {L : Measure E} (hv : Measurable V) (hy : Measurable Y)
    (hc : MeasurableSet C) (f : D →ᵇ ℝ) :
    (∫ z, chooseTest f z ∂(L.map (fun x => (V x,markEvent C (Y x))))) =
    ∫ x in Y ⁻¹' C, f (V x) ∂L := by
  rw [integral_map (φ := fun x => (V x,markEvent C (Y x))) (hv.prodMk ((markEvent_meas hc).comp hy)).aemeasurable
    (chooseTest f).continuous.measurable.aestronglyMeasurable,← integral_indicator (hy hc)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (if markEvent C (Y x) then f (V x) else (0:ℝ)) = _
  by_cases hh : Y x ∈ C <;> simp [markEvent,hh]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.chooseTest_integral

