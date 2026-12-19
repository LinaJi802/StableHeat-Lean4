import checks.VagueLaw

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

variable {E D : Type*} [TopologicalSpace E]
  [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
  [Nonempty D] [StandardBorelSpace D]
  {Y : E → Measure StableHeat.Mark} {g : Measure StableHeat.Mark → D}
variable [MeasurableSpace E] [OpensMeasurableSpace E]
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {τ : Measure (Measure StableHeat.Mark)}
variable [HasOuterApproxClosed E] {ι : Type*} [Countable ι]
  {Z : ι → E → Measure StableHeat.Mark} {τs : ι → Measure (Measure StableHeat.Mark)}
  {W : ι → Measure StableHeat.Mark → D}
  {φ : ℝ → ℝ}

theorem adjoin_all (hw : Tendsto ρs atTop (𝓝 ρ)) (hp : ∀ j, Vague (Z j))
    (hπ : ∀ j i, (ρs i : Measure E).map (Z j) = τs j) (hf : ∀ j, Measurable (W j)) :
    Tendsto (fun i => (ρs i).map fun x => (x,fun j => W j (Z j x))) atTop
      (𝓝 (ρ.map fun x => (x,fun j => W j (Z j x)))) := by
  apply weak_map hw (measurable_id'.prodMk
    (Measurable.of_eval fun j => (hf j).comp (hp j).measurable))
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := ENNReal.exists_pos_sum_of_countable' hε ι
  choose K hK hc hb using fun j => (hp j).large (hπ j) (hf j) (hδ j).ne'
  refine ⟨⋂ j, K j,isClosed_iInter hK,continuous_id.continuousOn.prodMk
    (continuousOn_pi.mpr (fun j => (hc j).mono (iInter_subset K j))),fun n => ?_⟩
  rw [compl_iInter]
  exact (measure_iUnion_le _).trans ((tsum_le_tsum (fun j => hb j n)).trans hd.le)

scoped instance timeSecond (T) : SecondCountableTopology (Timeline T) := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  infer_instance

set_option synthInstance.maxHeartbeats 90000 in
theorem adjoin_cells (hw : Tendsto ρs atTop (𝓝 ρ)) (hp : ∀ j, Vague (Z j))
    (hπ : ∀ j i, (ρs i : Measure E).map (Z j) = τs j) (a T l) (hφ : Measurable φ) :
    Tendsto (fun i => (ρs i).map fun x => (x,fun j => cellVector a T l φ (Z j x))) atTop
      (𝓝 (ρ.map fun x => (x,fun j => cellVector a T l φ (Z j x)))) := by
  exact adjoin_all hw hp hπ fun _ => cellVector_meas a T l hφ

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.adjoin_all
#print axioms Manuscript.Mesh.adjoin_cells

