import checks.RestrictedMarkEvent

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

open TopologicalSpace
variable {E D G : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E] [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → D} {W : E → G} {Y : E → Measure StableHeat.Mark} {s a : ℝ}

variable [SecondCountableTopology D] [MetrizableSpace D] [BorelSpace D]

/-- Pass independence across the weak limit using a.s. continuity
    of field observations and temporally restricted point tests. -/
theorem Vague.split_by_tests (h : Vague Y) (hw : Tendsto ρs atTop (𝓝 ρ))
    (hm : (ρ : Measure E).map Y = Counting.shared a) (hs : 0 ≤ s) (hv : Continuous V)
    (he : ∀ i, splitAtTime s (ρs i : Measure E) V Y) :
    splitAtTime s (ρ : Measure E) V Y := by
  refine h.split_events hv.measurable (fun u v hu hv' => ?_)
  let := hu.to_subtype
  let := hv'.to_subtype
  refine independent_at_continuity hw
    (hv.measurable.prodMk ((listTests_meas _).comp ((early_borel _).comp h.measurable)))
    ((listTests_meas _).comp ((later_meas _).comp h.measurable)) ?_ ?_
  · filter_upwards [h.time_tests hm hs] with z hz
    exact ⟨hv.continuousAt.prodMk (continuousAt_pi.mpr fun i => (hz i.val).1),
      continuousAt_pi.mpr fun i => (hz i.val).2⟩
  intro i
  exact IndepFun.comp (he i)
    (measurable_fst.prodMk ((listTests_meas u).comp measurable_snd)) (listTests_meas v)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Vague.split_by_tests

