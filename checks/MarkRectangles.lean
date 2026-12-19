import checks.PercentileCondition

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

def markRectangle (a : ℝ) (j : ℕ) (I : Finset ℕ) (D : ℕ → Set ℝ) :=
  {ω | ∀ k ∈ I, percentile a j k ω ∈ D k}

lemma markRectangle_meas {D : ℕ → Set ℝ} (hD : ∀ i, MeasurableSet (D i)) (a j I) :
    MeasurableSet (markRectangle a j I D) :=
  by
    simp only [markRectangle,ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (percentile_meas a j k) (hD k)

lemma markRectangle_same (h : SameSite a j p q) (hi : i ∉ I)
    (he : index a j ω p = i) (D : ℕ → Set ℝ) :
    mark a ω p ∈ markRectangle a j I D ↔ mark a ω q ∈ markRectangle a j I D := by
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have hn : index a j ω p ≠ k := fun h' => hi ((h'.symm.trans he) ▸ hk)
  rw [h.percentile_unchanged hn]

theorem rectangle_law (ha : a ∈ Ioo (1:ℝ) 2) {D : ℕ → Set ℝ}
    (hD : ∀ i, MeasurableSet (D i)) {A : Set World} (hm : MeasurableSet A)
    (hA : ∀ {p q : Mark} {ω : World}, SameSite a j p q → (mark a ω p ∈ A ↔ mark a ω q ∈ A))
    (ho : ∀ ω ∈ A, ∀ i ∈ I, occurs a j i ω) :
    base a (markRectangle a j I D ∩ A) = (∏ i ∈ I, uniform (D i)) * base a A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [markRectangle]
  | @insert i I hi ih =>
    have hh : Ignores a j i (fun ω => flag (ω ∈ markRectangle a j I D ∩ A)) :=
      fun hs he => flag_eq (and_congr (markRectangle_same hs hi he D) (hA hs))
    have h := percentile_event ha (hD i) ((markRectangle_meas hD a j I).inter hm) hh
    have hi' : ∀ ω ∈ A, occurs a j i ω := fun ω hω => ho ω hω i (Finset.mem_insert_self ..)
    have he : {ω | occurs a j i ω ∧ percentile a j i ω ∈ D i ∧ ω ∈ markRectangle a j I D ∩ A} =
        markRectangle a j (insert i I) D ∩ A := by
      ext ω
      simp only [markRectangle,mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      exact ⟨fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h => ⟨hi' ω h.2,h.1.1,h.1.2,h.2⟩⟩
    have hf : {ω | occurs a j i ω ∧ ω ∈ markRectangle a j I D ∩ A} =
        markRectangle a j I D ∩ A :=
      Set.ext fun ω => ⟨fun h => h.2,fun h => ⟨hi' ω h.2,h⟩⟩
    rw [he,hf,ih (fun ω hω k hk => ho ω hω k (Finset.mem_insert_of_mem hk))] at h
    rw [h,Finset.prod_insert hi,mul_assoc]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.markRectangle_meas
#print axioms StableHeat.Selection.Randomized.markRectangle_same
#print axioms StableHeat.Selection.Randomized.rectangle_law

