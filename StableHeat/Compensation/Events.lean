import StableHeat.Compensation.Cells

/-! Extension from elementary indicators to predictable events
using the π–λ theorem on each finite window. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ} {D : Set Mark}
  {A : Set (Ω × Mark)} {H : Ω × Mark → ℝ≥0∞}

theorem event_compensation (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hd : Box a s t D) (hA : MeasurableSet[predict ℱ] A) : CountLaw N D A := by
  let _ : IsFiniteMeasure ((intensity a).restrict D) := ⟨by simp [hd.finite]⟩
  have hp : IsPiSystem (gates ℱ) := fun _ h _ k _ => (gate_ring ℱ).inter_mem h k
  induction A,hA using MeasurableSpace.induction_on_inter
    (show predict ℱ = _ from rfl) hp with
  | empty => exact gate_compensation N hs ht hd (gate_ring ℱ).empty_mem
  | basic A hA => exact gate_compensation N hs ht hd hA
  | compl A hA ih =>
    have hm := predict_le ℱ A hA
    have hu := gate_compensation N hs ht hd (gates_univ ℱ)
    have he : sliceCount N D Aᶜ =ᵐ[P] fun w => sliceCount N D univ w - sliceCount N D A w := by
      filter_upwards [hd.ae_finite N hs ht] with w hf
      rw [sliceCount,sliceCount,sliceCount,preimage_compl,preimage_univ,
        measure_compl (measurable_prodMk_left hm) (measure_ne_top _ _)]
    refine ⟨(hu.1.sub ih.1).congr he.symm,?_⟩
    have hf := ih.2.trans_ne (measure_ne_top _ _)
    rw [lintegral_congr_ae he,lintegral_sub' ih.1 hf,ih.2,hu.2,measure_compl hm (measure_ne_top _ _)]
    exact ae_of_all _ fun w => measure_mono (preimage_mono (subset_univ A))
  | iUnion B hd' hB ih =>
    have hm (i) := predict_le ℱ (B i) (hB i)
    have he (w) : sliceCount N D (⋃ i, B i) w = ∑' i, sliceCount N D (B i) w := by
      rw [sliceCount,preimage_iUnion,measure_iUnion (fun i j hij => Disjoint.preimage (Prod.mk w) (hd' hij)) (fun i => measurable_prodMk_left (hm i))]
      rfl
    rw [CountLaw,funext he]
    refine ⟨AEMeasurable.tsum (fun i => (ih i).1),?_⟩
    rw [lintegral_tsum (fun i => (ih i).1),measure_iUnion hd' hm]
    exact tsum_congr fun i => (ih i).2

end StableHeat.Poisson
