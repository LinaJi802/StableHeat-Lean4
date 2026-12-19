import checks.StartingLog

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The actual fixed-h mass and inverse-gap localization. The key
pathwise fact is eventual equality with the stopped time, not just
convergence in distribution. -/
variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "S₀" => record X Y u u' a z h Z b₀

local notation "τ₀" => ell h / 2
local notation "τ₁" => LogSample.stop (S₀) (ell h)

def oldTime (h : ℝ) (b : (ℝ × ℝ) × Ω) (t : ℝ) := age h b.1.1 t

def cutHeight (X Y : Path Ω) (a h : ℝ) (b : (ℝ × ℝ) × Ω) (t : ℝ) :=
  max (mass (X (oldTime h b t) b.2)) (testGap X Y a h b t)⁻¹

def cutTime (T : ℝ) (F : ℝ → ℝ) (n : ℕ) :=
  sInf {s | s = T ∨ (0 ≤ s ∧ (n:ℝ) < F s)}

lemma cut_range (ht : 0 ≤ T) (n : ℕ) :
    cutTime T f n ∈ Icc 0 T := by
  let A := {s | s = T ∨ (0 ≤ s ∧ (n:ℝ) < f s)}
  have he : T ∈ A := Or.inl rfl
  have hi : ∀ s ∈ A, 0 ≤ s := by rintro s (rfl|h); exact ht; exact h.1
  exact ⟨le_csInf ⟨_,he⟩ hi,csInf_le ⟨0,hi⟩ he⟩

lemma cut_exact (ht : 0 ≤ T) (hc : ∀ s ∈ Icc 0 T, f s ≤ C) :
    ∀ᶠ n : ℕ in atTop, cutTime T f n = T := by
  obtain ⟨k,hk⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop k] with n hn
  apply le_antisymm (cut_range (f := f) ht n).2
  refine le_csInf ⟨T,Or.inl rfl⟩ ?_
  rintro s (rfl|⟨hs,hv⟩)
  · exact le_rfl
  by_contra! hh
  exact (not_lt_of_ge ((hc s ⟨hs,hh.le⟩).trans
    (hk.le.trans (Nat.cast_le.mpr hn)))) hv

lemma Live.cut_bound (L : Live X Y u u' a z h b₀) (hw : Wide a h) (hz : 0 < z)
    (hp : Cad (fun s => X s b₀.2)) :
    ∃ B, ∀ t ∈ Icc 0 (spanTime h b₀.1.1), cutHeight X Y a h b₀ t ≤ B := by
  obtain ⟨C,_,hC⟩ := Cad.mass hp (T := b₀.1.1)
  obtain ⟨δ,hδ,hh⟩ := L.separated_test (Z := fun _ _ => 0) hw hz
  exact ⟨max C δ⁻¹,fun t ht => max_le_max (hC _ (hw.actual L.inRect.1 ht).1)
    (by simpa only [one_div] using one_div_le_one_div_of_le hδ (hh _ ht).1)⟩

lemma Live.cut_eventually (L : Live X Y u u' a z h b₀) (hw : Wide a h) (hz : 0 < z)
    (hp : Cad (fun s => X s b₀.2)) (ht : T ∈ Icc 0 (spanTime h b₀.1.1)) :
    ∀ᶠ n : ℕ in atTop, cutTime T (cutHeight X Y a h b₀) n = T := by
  obtain ⟨C,hC⟩ := L.cut_bound hw hz hp
  exact cut_exact ht.1 (fun s hs => hC s (Icc_subset_Icc_right ht.2 hs))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.cut_range
#print axioms StableHeat.Growth.Sampling.cut_exact
#print axioms StableHeat.Growth.Sampling.Live.cut_bound
#print axioms StableHeat.Growth.Sampling.Live.cut_eventually

