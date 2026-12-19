import checks.VagueEarly
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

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

theorem mapping_at_continuity (hw : Tendsto ρs atTop (𝓝 ρ)) (hm : Measurable V)
    (hc : ∀ᵐ z ∂(ρ : Measure E), ContinuousAt V z) :
    Tendsto (fun n => (ρs n).map V) atTop (𝓝 (ρ.map V)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro B hb
  simp_rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hm hb.measurableSet]
  have hh : closure (V ⁻¹' B) ≤ᵐ[(ρ : Measure E)] V ⁻¹' B := by
    filter_upwards [hc] with x hx hmem
    by_contra h
    have he : V ⁻¹' Bᶜ ∈ 𝓝 x := hx.preimage_mem_nhds (hb.isOpen_compl.mem_nhds h)
    obtain ⟨y,hy,hn⟩ := mem_closure_iff_nhds.mp hmem _ he
    exact hy hn
  exact (limsup_le_limsup (Eventually.of_forall (fun _ => measure_mono subset_closure))).trans
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw isClosed_closure).trans
      (measure_mono_ae hh))

variable [SecondCountableTopology D] [SecondCountableTopology G]
  [MetrizableSpace D] [MetrizableSpace G] [BorelSpace D] [BorelSpace G]

theorem independent_at_continuity (hw : Tendsto ρs atTop (𝓝 ρ))
    (hm : Measurable V) (hn : Measurable W)
    (hc : ∀ᵐ z ∂(ρ : Measure E), ContinuousAt V z ∧ ContinuousAt W z)
    (hi : ∀ i, IndepFun V W (ρs i : Measure E)) : IndepFun V W (ρ : Measure E) := by
  have hd := mapping_at_continuity hw hm (hc.mono fun _ h => h.1)
  have he := mapping_at_continuity hw hn (hc.mono fun _ h => h.2)
  have hg := mapping_at_continuity hw (hm.prodMk hn) (hc.mono fun _ h => h.1.prodMk h.2)
  have hf (i) : (ρs i).map (fun x => (V x,W x)) = ((ρs i).map V).prod ((ρs i).map W) :=
    ProbabilityMeasure.toMeasure_injective
      ((indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hn.aemeasurable).mp (hi i))
  simp_rw [hf] at hg
  apply (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hn.aemeasurable).mpr
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hg
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hd.prodMk_nhds he)))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.mapping_at_continuity
#print axioms Manuscript.Mesh.independent_at_continuity

