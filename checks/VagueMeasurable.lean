import checks.VagueOpen

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open TopologicalSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {U V K : Set X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {f : X → ℝ}
  {E : Type*} [MeasurableSpace E] {Y : E → Measure X}

theorem vague_measurable (hU : IsOpen U) (hs : ∀ z, ∀ᵐ x ∂Y z, x ∈ U)
    (hfin : ∀ z, FiniteInside U (Y z))
    (hm : ∀ f : TestFamily U, Measurable fun z => observe f (Y z)) :
    Measurable Y := by
  obtain ⟨K,V,_,hV,hc,ho,hs',hu,he,_⟩ := open_exhaustion hU
  have hr (n) : Measurable (fun z => (Y z).restrict (V n)) := by
    apply open_measurable
    · intro A hA
      simp only [Measure.restrict_apply hA.measurableSet]
      exact vague_open hfin hm (hA.inter (ho n))
        (inter_subset_right.trans ((hs' n).trans (hu n)))
    exact fun z => isFiniteMeasure_restrict.mpr
      ((measure_mono (hs' n)).trans_lt (hfin z _ (hc n) (hu n))).ne
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  refine measurable_of_tendsto_metrizable (fun n => (Measure.measurable_coe hA).comp (hr n))
    (tendsto_pi_nhds.mpr fun z => ?_)
  have hi := tendsto_measure_iUnion_atTop (μ := Y z)
    (show Monotone fun n => A ∩ V n from fun _ _ h => inter_subset_inter_right A (hV h))
  rw [← inter_iUnion,he,← Measure.restrict_apply hA,
    Measure.restrict_eq_self_of_ae_mem (hs z)] at hi
  exact hi.congr' (Eventually.of_forall fun i => (Measure.restrict_apply hA).symm)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.vague_measurable

