import checks.BoxInterior

noncomputable section
namespace StableHeat.Cert
open Real Set Filter Topology
open scoped ENNReal NNReal

variable {a w : ℝ} {A W : ℤ} {b : Bool} {k n : ℕ} {Y D Z : Box}

/-- Every accepted slab, with its actual boxes, both inclusion
properties and enclosure throughout the slab. -/
def SlabVerified (A : ℤ) (b : Bool) (W : ℤ) (a : ℝ) (y : ℝ → Vec) (k : ℕ) : Prop :=
  ∃ Y, run A b W k = some Y ∧ Y.Holds (y (timeAt k)) ∧
    let D := proposed A k Y
    ok A b k Y D = true ∧
    (stepImage a k Y D ⊆ interior {v | D.Holds v}) ∧
    ({v | (imageBox A k Y D).Holds v} ⊆ interior {v | D.Holds v}) ∧
    (∀ t ∈ Icc (timeAt k) (timeAt (k+1)), D.Holds (y t)) ∧
    (nextBox A k Y D).Holds (y (timeAt (k+1))) ∧
    (b = true → ∀ v, D.Holds v → 99988 / 100000 < v 2)

theorem slab_verified (ha : Represents A a) (hw : (W:ℝ) = w * scale)
    (P : Curve a w) (hr : run A b W 500 = some Z) (hk : k < 500) :
    SlabVerified A b W a P.y k := by
  have h := Nat.succ_le_of_lt hk
  obtain ⟨z,hz⟩ := run_prefix hr h
  obtain ⟨Y,hy,ht,hnext⟩ := previous_box hz
  have h₀ : 0 ≤ timeAt k := by simpa only [time_zero] using time_mono (Nat.zero_le k)
  have h₁ : timeAt (k+1) ≤ 10 := by simpa only [time_final] using time_mono h
  have hi : Icc (timeAt k) (timeAt (k+1)) ⊆ window :=
    (Icc_subset_Icc h₀ h₁).trans covers
  have hstart := (run_sound ha hw P hk.le hy).1
  refine ⟨Y,hy,hstart,ht,?_⟩
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ht
  obtain ⟨⟨hc,hfit⟩,hg⟩ := ht
  exact ⟨strict_inclusion ha hfit,interval_interior hfit,P.whole_slab ha hi hstart hc hfit,
    hnext.symm ▸ (run_sound ha hw P h hz).1,
    fun hb v hv => raw_positive hv (hg.resolve_left (by simp [hb]))⟩

/-- Existence for the original, uncut equations on the full interval
and equation (2.42) for each of the 500 steps, in the same witness. -/
theorem verified_curve (ha : Represents A a) (hw : (W:ℝ) = w * scale)
    {test : Box → Bool} (ht : (run A b W 500).any test = true) :
    ∃ y : ℝ → Vec, y 0 = ![w,0,1,0] ∧
      (∀ x ∈ Icc (0:ℝ) 10, HasDerivAt y (rhs a x (y x)) x) ∧
      (∀ k < 500, SlabVerified A b W a y k) ∧
      (∃ B, test B = true ∧ B.Holds (y 10)) ∧
      (b = true → ∀ t ∈ Icc (0:ℝ) 10, 99988 / 100000 < y t 2) := by
  obtain ⟨P⟩ := exists_curve a w
  cases hr : run A b W 500 with
  | none => simp [hr] at ht
  | some Z =>
    obtain ⟨he,hs⟩ := run_sound ha hw P le_rfl hr
    rw [time_final] at he hs
    exact ⟨P.y,P.init,fun x hx => P.ode _ (covers hx) (hs x hx (by decide)).1.le,
      fun k hk => slab_verified ha hw P hr hk,⟨Z,by simpa [hr] using ht,he⟩,
      fun hb t ht => (hs t ht (by decide)).2 hb⟩

end StableHeat.Cert

#print axioms StableHeat.Cert.slab_verified
#print axioms StableHeat.Cert.verified_curve

