import checks.ShootingTable

noncomputable section
namespace StableHeat.Cert
open Real Set Filter Topology
variable {a w : ℝ} {A W : ℤ} {b : Bool} {k n : ℕ} {Y D Z : Box}

/-- The (j+1)-st candidate if every earlier test failed. Each update
touches just those components whose strict inclusion test failed. -/
def candidate (A : ℤ) (k : ℕ) (Y D : Box) (n : ℕ) : Box :=
  (fun E => Box.zip I.update (imageBox A k Y E) E)^[n] D

lemma find_success (hf : (imageBox A k Y (findBox A k Y n D)).fits (findBox A k Y n D) = true) :
    ∃ j ≤ n, candidate A k Y D j = findBox A k Y n D ∧
      ∀ i < j, (imageBox A k Y (candidate A k Y D i)).fits (candidate A k Y D i) = false := by
  induction n generalizing D with
  | zero => exact ⟨0,le_rfl,rfl,fun i hi => by omega⟩
  | succ n ih =>
    cases h : (imageBox A k Y D).fits D with
    | true => exact ⟨0,Nat.zero_le _,by simp [candidate,findBox,h],fun i hi => by omega⟩
    | false =>
      rw [findBox] at hf ⊢
      simp only [h,Bool.false_eq_true,↓reduceIte] at hf ⊢
      obtain ⟨j,hj,he,hprev⟩ := ih hf
      refine ⟨j+1,Nat.succ_le_succ hj,he,fun i hi => ?_⟩
      cases i with
      | zero => exact h
      | succ i => exact hprev i (Nat.lt_of_succ_lt_succ hi)

theorem four_tests (h : ok A b k Y (proposed A k Y) = true) :
    let trial := candidate A k Y (Y.map I.enlarge)
    ∃ j < 4, trial j = proposed A k Y ∧
      (imageBox A k Y (trial j)).fits (trial j) = true ∧
      (∀ i < j, (imageBox A k Y (trial i)).fits (trial i) = false) ∧
      (b = true → 99988 * 10^71 < (trial j).g.lo) := by
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨j,hj,he,hp⟩ := find_success (n := 3) (D := Y.map I.enlarge)
    (A := A) (k := k) (Y := Y) h.1.2
  change candidate A k Y (Y.map I.enlarge) j = proposed A k Y at he
  refine ⟨j,Nat.lt_succ_of_le hj,he,?_,hp,?_⟩
  · rw [he]; exact h.1.2
  · rw [he]; exact fun hb => h.2.resolve_left (by simp [hb])

end StableHeat.Cert

#print axioms StableHeat.Cert.find_success
#print axioms StableHeat.Cert.four_tests
