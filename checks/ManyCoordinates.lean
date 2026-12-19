import checks.FixedMarginal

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
variable [OpensMeasurableSpace B] {ι : Type*} [Countable ι]
  {p : ι → E → B} {τ : ι → Measure B} [∀ j, IsFiniteMeasure (τ j)]
  [∀ j, (τ j).OuterRegular] {Y : ι → B → D}

theorem adjoin_many (hw : Tendsto ρs atTop (𝓝 ρ))
    (hp : ∀ j, Continuous (p j)) (hm : ∀ j, Measurable (p j))
    (hπ : ∀ j i, (ρs i : Measure E).map (p j) = τ j) (hf : ∀ j, Measurable (Y j)) :
    Tendsto (fun i => (ρs i).map fun x => (x,fun j => Y j (p j x))) atTop
      (𝓝 (ρ.map fun x => (x,fun j => Y j (p j x)))) := by
  apply weak_map hw (measurable_id'.prodMk (Measurable.of_eval fun j => (hf j).comp (hm j)))
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := ENNReal.exists_pos_sum_of_countable' hε ι
  choose K hK hc hb using fun j => large_fiber (hp j) (hm j) (hπ j) (hf j) (hδ j).ne'
  refine ⟨⋂ j, K j,isClosed_iInter hK,continuous_id.continuousOn.prodMk
    (continuousOn_pi.mpr (fun j => (hc j).mono (iInter_subset K j))),fun n => ?_⟩
  rw [compl_iInter]
  exact (measure_iUnion_le _).trans ((tsum_le_tsum (fun j => hb j n)).trans hd.le)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.adjoin_many

