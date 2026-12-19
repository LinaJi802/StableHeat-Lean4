import checks.LusinSet

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

variable {E G : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E} {g : E → G}

theorem weak_map (hw : Tendsto ρs atTop (𝓝 ρ)) (hm : Measurable g)
    (hc : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K, IsClosed K ∧ ContinuousOn g K ∧
      ∀ n, (ρs n : Measure E) Kᶜ ≤ ε) :
    Tendsto (fun n => (ρs n).map g) atTop (𝓝 (ρ.map g)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨K,hK,hg,hμ⟩ := hc ε (ENNReal.coe_ne_zero.mpr hε.ne')
  let C := K ∩ g ⁻¹' A
  have he := hg.preimage_isClosed_of_isClosed hK hA
  have hu : g ⁻¹' A ⊆ C ∪ Kᶜ := by unfold C; grind
  calc
    _ ≤ limsup ((fun n => (ρs n : Measure E) C) + fun _ => (ε:ℝ≥0∞)) atTop := by
      refine limsup_le_limsup (Eventually.of_forall ?_)
      intro n
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hm hA.measurableSet]
      exact (measure_mono hu).trans ((measure_union_le _ _).trans (add_le_add le_rfl (hμ n)))
    _ ≤ limsup (fun n => (ρs n : Measure E) C) atTop +
        limsup (fun _ : ℕ => (ε:ℝ≥0∞)) atTop := ENNReal.limsup_add_le _ _
    _ ≤ (ρ : Measure E) C + ε := by
      rw [limsup_const]
      exact add_le_add (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw he) le_rfl
    _ ≤ _ := by
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hm hA.measurableSet]
      exact add_le_add (measure_mono inter_subset_right) le_rfl

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.weak_map

