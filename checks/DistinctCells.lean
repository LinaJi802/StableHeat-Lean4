import checks.QuadraticCells

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {ι : Type*} {F : ℝ → ℝ → ℝ} {p : ι → ℝ} {E : Finset ι}

def Fine (s t : ℝ) (F : ℝ → ℝ → ℝ) := ∀ l r, s ≤ l → l ≤ r → r ≤ t → 0 ≤ F l r

lemma Fine.inside (hF : Fine s t F) (hs : s ≤ u) (ht : v ≤ t) : Fine u v F :=
  fun _ _ hl hlr hr => hF _ _ (hs.trans hl) hlr (hr.trans ht)

lemma split_nn (hst : s ≤ t) (hF : Fine s t F) (n : ℕ) : 0 ≤ splitSum F n s t := by
  induction n generalizing s t with
  | zero => exact hF s t le_rfl hst le_rfl
  | succ n ih =>
    rw [split_succ]
    exact add_nonneg (ih (by linarith) (hF.inside le_rfl (by linarith)))
      (ih (by linarith) (hF.inside (by linarith) le_rfl))

def termAt (F : ℝ → ℝ → ℝ) (n : ℕ) (s t r : ℝ) :=
  F (cell n s t r).1 (cell n s t r).2

lemma distinct_bound (hst : s ≤ t) (hF : Fine s t F) (hE : ∀ i ∈ E, p i ∈ Ioc s t)
    (hu : Set.InjOn (fun i => cell n s t (p i)) (↑E : Set ι)) :
    (∑ i ∈ E, termAt F n s t (p i)) ≤ splitSum F n s t := by
  classical
  induction n generalizing s t E with
  | zero =>
    rcases E.eq_empty_or_nonempty with h|⟨i,hi⟩
    · rw [h,Finset.sum_empty]; exact split_nn hst hF _
    · rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => (hji (hu hj hi rfl)).elim)]
      exact le_rfl
  | succ n ih =>
    let m := (s+t)/2
    have hl : s ≤ m := by unfold m; linarith
    have hr : m ≤ t := by unfold m; linarith
    rw [← Finset.sum_filter_add_sum_filter_not E (fun i => p i ≤ m),split_succ]
    apply add_le_add
    · let A := E.filter fun i => p i ≤ m
      have he (i) (hi : i ∈ A) :
          cell (n+1) s t (p i) = cell n s m (p i) := by
        rw [cell,ite_eq_left (Finset.mem_filter.mp hi).2]
      refine le_trans (le_of_eq (Finset.sum_congr (s₂ := A) rfl
        (g := fun i => termAt F n s m (p i)) ?_))
        (ih hl (hF.inside le_rfl hr) ?_ ?_)
      · intro i hi
        simp only [termAt,he i hi]
      · intro i hi
        obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
        exact ⟨(hE i hi).1,hp⟩
      · intro i hi j hj hq
        exact hu (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
          ((he i hi).trans (hq.trans (he j hj).symm))
    · let A := E.filter fun i => ¬ p i ≤ m
      have he (i) (hi : i ∈ A) :
          cell (n+1) s t (p i) = cell n m t (p i) := by
        rw [cell,ite_eq_right (Finset.mem_filter.mp hi).2]
      refine le_trans (le_of_eq (Finset.sum_congr (s₂ := A) rfl
        (g := fun i => termAt F n m t (p i)) ?_))
        (ih hr (hF.inside hl le_rfl) ?_ ?_)
      · intro i hi
        simp only [termAt,he i hi]
      · intro i hi
        obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
        exact ⟨lt_of_not_ge hp,(hE i hi).2⟩
      · intro i hi j hj hq
        exact hu (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
          ((he i hi).trans (hq.trans (he j hj).symm))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.split_nn
#print axioms StableHeat.Growth.Sampling.Quadratic.distinct_bound

