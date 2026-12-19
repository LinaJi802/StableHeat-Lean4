import checks.MeasurableCover

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open PiNat Function
variable {I : Type*} [MeasurableSpace I] {P : Measure I} [SFinite P]

lemma branch_exists {Q : Set Branch → Prop} (h₀ : Q univ)
    (hs : ∀ (n : ℕ) (x : Branch), Q (cylinder x n) →
      ∃ y ∈ cylinder x n, Q (cylinder y (n+1))) :
    ∃ w : Branch, ∀ n, Q (cylinder w n) := by
  let X (n : ℕ) := {v : Branch // Q (cylinder v n)}
  have he (n) (u : X n) : ∃ v : X (n+1), v.val ∈ cylinder u.val n := by
    obtain ⟨y,hy,h⟩ := hs n u.val u.property
    exact ⟨⟨y,h⟩,hy⟩
  let z : X 0 := ⟨fun _ => 0,by simpa using h₀⟩
  let p : (n : ℕ) → X n := Nat.rec (motive := X) z (fun n u => (he n u).choose)
  have hp (n) : (p (n+1)).val ∈ cylinder (p n).val n := (he n (p n)).choose_spec
  let w : Branch := fun j => (p (j+1)).val j
  have hw (n) : w ∈ cylinder (p n).val n := by
    intro j hj
    induction n, hj using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (hp n j hn).symm
  exact ⟨w,fun n => by rw [mem_cylinder_iff_eq.mp (hw n)]; exact (p n).property⟩

lemma countable_step (A : Set Branch → Set I) (n : ℕ)
    (hs : ∀ x : Branch, A (cylinder x n) ⊆ ⋃ k, A (cylinder (update x n k) (n+1))) :
    ∀ᵐ w ∂P, ∀ x : Branch, w ∈ toMeasurable P (A (cylinder x n)) →
      ∃ y ∈ cylinder x n, w ∈ toMeasurable P (A (cylinder y (n+1))) := by
  have h : ∀ᵐ w ∂P, ∀ s ∈ range (fun x : Branch => cylinder x n),
      w ∈ toMeasurable P (A s) → ∃ y ∈ s, w ∈ toMeasurable P (A (cylinder y (n+1))) := by
    refine (ae_ball_iff (countable_cells n)).mpr ?_
    rintro _ ⟨x,rfl⟩
    have h₁ : A (cylinder x n) ⊆ ⋃ k, toMeasurable P (A (cylinder (update x n k) (n+1))) :=
      (hs x).trans (iUnion_mono fun _ => subset_toMeasurable _ _)
    filter_upwards [cover_le (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable _ _) h₁]
      with w hw hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hw hx)
    exact ⟨_,update_mem_cylinder _ _ k,hk⟩
  exact h.mono fun _ hw x => hw _ ⟨x,rfl⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.branch_exists
#print axioms StableHeat.Growth.Sampling.countable_step

