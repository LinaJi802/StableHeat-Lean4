import checks.CenteredSampling

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
/-! For first contacts with a closed boundary, projections of Borel
events need only be measurable for the completion of the sampling law.
We first work with cylinders in Baire space. -/
open PiNat Function
abbrev Branch := ℕ → ℕ
variable {I : Type*} [MeasurableSpace I] {P : Measure I} [SFinite P]

lemma cover_le {s t : Set I} (ht : MeasurableSet t) (hs : s ⊆ t) :
    toMeasurable P s ≤ᵐ[P] t := by
  rw [ae_subset,Set.sdiff_eq,Measure.measure_toMeasurable_inter_of_sfinite ht.compl,← Set.sdiff_eq,
    sdiff_eq_empty.mpr hs,measure_empty]

lemma countable_cells (n : ℕ) :
    (range (fun v : Branch => cylinder v n)).Countable := by
  let ext (s : Fin n → ℕ) : Branch := fun j => if hj : j < n then s ⟨j,hj⟩ else 0
  apply (Set.countable_range (fun s => cylinder (ext s) n)).mono
  rintro _ ⟨v,rfl⟩
  refine ⟨fun j => v j,mem_cylinder_iff_eq.mp ?_⟩
  intro j hj
  simp [ext,hj]

lemma in_image {Y : Type*} [TopologicalSpace Y] [T2Space Y] {F : Branch → Y}
    (hF : Continuous F) {z : Y} {v : Branch}
    (hz : ∀ n, z ∈ closure (F '' cylinder v n)) : F v = z := by
  by_contra he
  obtain ⟨U,V,hU,hV,h₁,h₂,hd⟩ := t2_separation he
  obtain ⟨n,hn⟩ := exists_disjoint_cylinder (hU.preimage hF).isClosed_compl
    (x := v) (show v ∉ (F ⁻¹' U)ᶜ from not_not.mpr h₁)
  obtain ⟨_,hV',w,hw,rfl⟩ := mem_closure_iff_nhds.mp (hz n) V (hV.mem_nhds h₂)
  exact Set.disjoint_left.mp hn (show w ∈ (F ⁻¹' U)ᶜ from
    fun hu => Set.disjoint_left.mp hd hu hV') hw

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.cover_le
#print axioms StableHeat.Growth.Sampling.countable_cells
#print axioms StableHeat.Growth.Sampling.in_image

