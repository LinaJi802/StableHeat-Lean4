import checks.IntegrateSimultaneous

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

lemma slot_mem (h : Candidates a j o.1 S) (hi : occurs a j i o.1) :
    slot a j i o ∈ S ∧ index a j o.1 (slot a j i o) = i := by
  obtain ⟨p,hp,he⟩ := (h.occurs_iff i).mp hi
  rw [slot,h.pick_eq hp he]
  exact ⟨hp,he⟩

lemma later (h : Candidates a j o.1 S) (he : o ∈ positions a j i k I) : i < k := by
  obtain ⟨hp,hp'⟩ := slot_mem h he.1
  obtain ⟨_,hq'⟩ := slot_mem h he.2.1
  exact hp' ▸ hq' ▸ h.index_lt hp he.2.2.1

lemma slot_injective (h : Candidates a j o.1 S) (hi : occurs a j i o.1) (hk : occurs a j k o.1)
    (he : slot a j i o = slot a j k o) : i = k :=
  (slot_mem h hi).2.symm.trans ((congrArg (index a j o.1) he).trans (slot_mem h hk).2)

lemma distinct_shells (U a d μ B K i k) :
    Pairwise (fun l n => Disjoint (pairEvent U a d μ B K i k l) (pairEvent U a d μ B K i k n)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hi hk => h (shell_unique hi.2.2.2.1 hk.2.2.2.1)

lemma selected_near (h : Candidates a U.j o.1 S)
    (he : o ∈ pairEvent U a d μ B K i k l) :
    slot a U.j i o ∈ selected U a d μ B K o.1 o.2 S ∧
    slot a U.j k o ∈ near (selected U a d μ B K o.1 o.2 S) (slot a U.j i o) (2*grid l) := by
  have hp := (slot_mem h he.1).1
  have hq := (slot_mem h he.2.1).1
  obtain ⟨hh,hi,hk⟩ := he.2.2.2
  exact ⟨mem_selected.mpr ⟨hp,hi⟩,mem_near.mpr ⟨mem_selected.mpr ⟨hq,hk⟩,he.2.2.1,
    (shell_small (h.hit hp) (h.hit hq) he.2.2.1 hh).le⟩⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.slot_mem
#print axioms StableHeat.Cut.Ranked.later
#print axioms StableHeat.Cut.Ranked.slot_injective
#print axioms StableHeat.Cut.Ranked.distinct_shells
#print axioms StableHeat.Cut.Ranked.selected_near

