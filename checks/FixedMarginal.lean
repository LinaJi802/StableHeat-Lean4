import checks.ClosedContinuity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open TopologicalSpace
variable {B D : Type*} [TopologicalSpace B] [MeasurableSpace B]
  [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [SecondCountableTopology D] {f : B → D}
variable {E G : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E} {g : E → G}

variable [OpensMeasurableSpace B] {prj : E → B} {τ : Measure B}
  [IsFiniteMeasure τ] [τ.OuterRegular]

omit [OpensMeasurableSpace E] [HasOuterApproxClosed E] in
theorem large_fiber (hp : Continuous prj) (hm : Measurable prj)
    (hprj : ∀ i, (ρs i : Measure E).map prj = τ) (hf : Measurable f)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, IsClosed K ∧ ContinuousOn (f ∘ prj) K ∧ ∀ n, (ρs n : Measure E) Kᶜ ≤ ε := by
  obtain ⟨L,hL,hb,hc⟩ := lusin_set τ hf hε
  refine ⟨prj ⁻¹' L,hL.preimage hp,hc.comp hp.continuousOn (mapsTo_preimage _ _),fun n => ?_⟩
  rw [← preimage_compl,← Measure.map_apply hm hL.measurableSet.compl,hprj]
  exact hb.le

theorem adjoin (hw : Tendsto ρs atTop (𝓝 ρ)) (hp : Continuous prj) (hm : Measurable prj)
    (hprj : ∀ i, (ρs i : Measure E).map prj = τ) (hf : Measurable f) :
    Tendsto (fun i => (ρs i).map fun x => (x,f (prj x))) atTop
      (𝓝 (ρ.map fun x => (x,f (prj x)))) := by
  apply weak_map hw (measurable_id'.prodMk (hf.comp hm))
  intro ε hε
  obtain ⟨K,hK,hc,hb⟩ := large_fiber hp hm hprj hf hε
  exact ⟨K,hK,continuous_id.continuousOn.prodMk hc,hb⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.large_fiber
#print axioms Manuscript.Mesh.adjoin

