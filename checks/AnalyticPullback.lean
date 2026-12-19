import checks.BranchSelection

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open PiNat Function
variable {I : Type*} [MeasurableSpace I] {P : Measure I} [SFinite P]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {q : I → Y}

theorem analytic_pullback {S : Set Y} (hS : AnalyticSet S) (hq : Measurable q) :
    NullMeasurableSet (q ⁻¹' S) P := by
  rcases hS with rfl|⟨F,hF,rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  let A := fun s : Set Branch => q ⁻¹' (F '' s)
  have ht (n) : ∀ᵐ w ∂P, ∀ x : Branch, w ∈ toMeasurable P (A (cylinder x n)) →
      ∃ y ∈ cylinder x n, w ∈ toMeasurable P (A (cylinder y (n+1))) := by
    apply countable_step A n
    intro x
    unfold A
    rw [← preimage_iUnion,← image_iUnion,iUnion_cylinder_update x n]
  have hc (n) : ∀ᵐ w ∂P, ∀ s ∈ range (fun x : Branch => cylinder x n),
      w ∈ toMeasurable P (A s) → q w ∈ closure (F '' s) := by
    refine (ae_ball_iff (countable_cells n)).mpr fun s _ =>
      cover_le (hq isClosed_closure.measurableSet) (preimage_mono subset_closure)
  refine ⟨toMeasurable P (A univ),measurableSet_toMeasurable _ _,?_⟩
  filter_upwards [ae_all_iff.mpr ht,ae_all_iff.mpr hc] with w hw hq'
  constructor
  · intro he
    apply subset_toMeasurable
    simpa only [A,image_univ] using he
  intro he
  obtain ⟨v,hv⟩ := branch_exists (Q := fun s => w ∈ toMeasurable P (A s)) he hw
  exact ⟨v,in_image hF fun n => hq' n _ ⟨v,rfl⟩ (hv n)⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.analytic_pullback

