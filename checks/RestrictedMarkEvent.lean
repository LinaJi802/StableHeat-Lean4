import checks.MappingAtContinuity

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

variable {E : Type*} [TopologicalSpace E] {Y : E → Measure StableHeat.Mark}
  {ν : Measure StableHeat.Mark} {s : ℝ} {f : TestFamily positiveSize} {x : E}

/-- Every Borel event of restricted measures here is a pullback along
    countably many evaluations by compactly supported continuous functions. -/
theorem Vague.event_on_restriction (h : Vague Y) (S : Set StableHeat.Mark)
    {C : Set (Measure StableHeat.Mark)} (hc : MeasurableSet C) :
    ∃ u : Set (TestFamily positiveSize), u.Countable ∧
      ∃ A : Set (↥u → ℝ), MeasurableSet A ∧
        (listTests u ∘ (fun z => (Y z).restrict S)) ⁻¹' A =
        (fun z => (Y z).restrict S) ⁻¹' C := by
  let W z := (Y z).restrict S
  let r := fun (f : TestFamily positiveSize) z => observe f (W z)
  let := sightings r
  have hm : Measurable W := vague_measurable positiveSize_open
    (fun z => ae_restrict_of_ae (h.region z)) (fun z K hk ht =>
      (Measure.restrict_le_self K).trans_lt (h.finite z K hk ht)) (sighting r)
  obtain ⟨u,hu,hm'⟩ := hm hc
  exact ⟨u,hu,MeasurableSpace.measurableSet_comap.mp hm'⟩

theorem Vague.split_events (h : Vague Y)
    {D : Type*} [MeasurableSpace D] {V : E → D} [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure E} [IsFiniteMeasure P] (hv : Measurable V)
    (hi : ∀ (u v : Set (TestFamily positiveSize)), u.Countable → v.Countable →
      IndepFun (fun z => (V z,listTests u (early s (Y z))))
        (fun z => listTests v (later s (Y z))) P) :
    splitAtTime s P V Y := by
  refine (split_iff hv h.measurable s).mpr fun C G hc hg => ?_
  obtain ⟨u,hu,A,ha,he⟩ := h.event_on_restriction {p | p.1 ∈ Ioc 0 s} hc
  obtain ⟨v,hv',B,hb,hf⟩ := h.event_on_restriction (after s) hg
  ext L hl
  have ht := (hi u v hu hv').measure_inter_preimage_eq_mul (L ×ˢ A) B (hl.prod ha) hb
  rw [Measure.map_apply hv hl,Measure.restrict_apply (hv hl),smul_apply,smul_eq_mul,
    Measure.map_apply hv hl,Measure.restrict_apply (hv hl),preimage_inter,mul_comm,← inter_assoc]
  change (listTests u ∘ (early s ∘ Y)) ⁻¹' A = Y ⁻¹' (early s ⁻¹' C) at he
  change (listTests v ∘ (later s ∘ Y)) ⁻¹' B = Y ⁻¹' (later s ⁻¹' G) at hf
  rw [← he,← hf]
  exact ht

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Vague.event_on_restriction
#print axioms Manuscript.Mesh.Vague.split_events

