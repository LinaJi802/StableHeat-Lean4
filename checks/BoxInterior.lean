import StableHeat.Cert.Sound

noncomputable section
namespace StableHeat.Cert
open Real Set Filter Topology
open scoped ENNReal NNReal

variable {a w : ℝ} {A W : ℤ} {b : Bool} {k n : ℕ} {Y D Z : Box}

/-- The pointwise vector sum Y + [0,h] f(X,D) of (2.42). -/
def stepImage (a : ℝ) (k : ℕ) (Y D : Box) : Set Vec :=
  {u | ∃ z : Vec, Y.Holds z ∧ ∃ r ∈ Icc (0:ℝ) step,
    ∃ t ∈ Icc (timeAt k) (timeAt (k+1)), ∃ v : Vec, D.Holds v ∧ u = z + r • rhs a t v}

lemma strict_inclusion (ha : Represents A a)
    (hf : (imageBox A k Y D).fits D = true) :
    stepImage a k Y D ⊆ interior {v | D.Holds v} := by
  rintro u ⟨z,hz,r,hr,t,ht,v,hv,rfl⟩
  refine mem_interior_iff_mem_nhds.mpr (Box.Inner.nhds (Box.Holds.inner ?_ hf))
  have hr' : r/step ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hr.1 step_pos.le,(div_le_one step_pos).mpr hr.2⟩
  intro i
  have he := image_contains ha hz i hr' ht hv
  rw [← mul_assoc,div_mul_cancel₀ _ step_pos.ne'] at he
  exact he

/-- The whole outward-rounded interval extension also lies in the interior. -/
theorem interval_interior (hf : (imageBox A k Y D).fits D = true) :
    {u : Vec | (imageBox A k Y D).Holds u} ⊆ interior {v | D.Holds v} :=
  fun _ hu => mem_interior_iff_mem_nhds.mpr (Box.Inner.nhds (Box.Holds.inner hu hf))

lemma previous_box (hr : run A b W (k+1) = some Z) :
    ∃ Y, run A b W k = some Y ∧
      ok A b k Y (proposed A k Y) = true ∧ nextBox A k Y (proposed A k Y) = Z := by
  rw [run] at hr
  cases h : run A b W k with
  | none => simp [h] at hr
  | some y =>
    have ho : ok A b k y (proposed A k y) = true := by
      by_contra hf
      simp [h,show ok A b k y (proposed A k y) = false from Bool.eq_false_iff.mpr hf] at hr
    exact ⟨y,rfl,ho,by simpa [h,ho] using hr⟩

lemma run_prefix (hr : run A b W n = some Z) (hk : k ≤ n) :
    ∃ Y, run A b W k = some Y := by
  induction n generalizing Z with
  | zero => exact ⟨Z,by simpa [Nat.eq_zero_of_le_zero hk] using hr⟩
  | succ n ih =>
    rcases hk.eq_or_lt with he|he
    · exact ⟨Z,by rw [he]; exact hr⟩
    obtain ⟨Y,hy,_⟩ := previous_box hr
    exact ih hy (Nat.le_of_lt_succ he)

end StableHeat.Cert

#print axioms StableHeat.Cert.strict_inclusion
#print axioms StableHeat.Cert.interval_interior
#print axioms StableHeat.Cert.previous_box
#print axioms StableHeat.Cert.run_prefix

