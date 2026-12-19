import checks.GridPath
import Mathlib.MeasureTheory.Measure.Regular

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

theorem lusin_set (μ : Measure B) [IsFiniteMeasure μ] [μ.OuterRegular]
    (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, IsClosed K ∧ μ Kᶜ < ε ∧ ContinuousOn f K := by
  obtain ⟨b,hb,_,hu⟩ := exists_countable_basis D
  let := hb.to_subtype
  obtain ⟨δ,hδ,hd⟩ := ENNReal.exists_pos_sum_of_countable' hε (↥b)
  have ho (i : ↥b) : ∃ U V : Set B, f ⁻¹' i.val ⊆ U ∧ IsOpen U ∧
      U \ f ⁻¹' i.val ⊆ V ∧ IsOpen V ∧ μ V < δ i := by
    have hm := hf (hu.isOpen i.property).measurableSet
    obtain ⟨U,hU,oU,_,hU'⟩ := hm.exists_isOpen_sdiff_lt (measure_ne_top μ _) (hδ i).ne'
    obtain ⟨V,hV,oV,hV'⟩ := (U \ f ⁻¹' i.val).exists_isOpen_lt_of_lt _ hU'
    exact ⟨U,V,hU,oU,hV,oV,hV'⟩
  choose U V hU oU hV oV hdV using ho
  let K := (⋃ i, V i)ᶜ
  refine ⟨K,(isOpen_iUnion oV).isClosed_compl,?_,?_⟩
  · rw [show Kᶜ = ⋃ i, V i from compl_compl _]
    exact (measure_iUnion_le V).trans_lt ((tsum_le_tsum (fun i => (hdV i).le)).trans_lt hd)
  rw [continuousOn_iff_continuous_domRestrict,hu.continuous_iff]
  intro s hs
  let i : ↥b := ⟨s,hs⟩
  have he : K.domRestrict f ⁻¹' s = (Subtype.val : K → B) ⁻¹' U i := by
    ext x
    refine ⟨fun h => hU i h,fun h => ?_⟩
    by_contra hn
    exact x.property (mem_iUnion.mpr ⟨i,hV i ⟨h,hn⟩⟩)
  rw [he]
  exact (oU i).preimage continuous_subtypeVal

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.lusin_set

