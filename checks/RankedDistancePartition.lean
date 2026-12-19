import checks.SingleRankConditional
import checks.LaterClassSum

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

/-- Cross terms on the actual ranked list, oriented by arrival time. -/
def oriented (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i k : ℕ) (o : Outcome) :=
  flag (o ∈ joined U a d μ B K H i k ∧ (slot a U.j i o).1 < (slot a U.j k o).1)

lemma class_partition (U a d μ B K H i k o) :
    oriented U a d μ B K H i k o =
      ∑' l, flag (o ∈ jointClass U a d μ B K H i k l) := by
  unfold oriented
  by_cases he : o ∈ joined U a d μ B K H i k ∧ (slot a U.j i o).1 < (slot a U.j k o).1
  · obtain ⟨l,hl⟩ := shell_cover he.2
    have h : o ∈ jointClass U a d μ B K H i k l :=
      ⟨⟨he.1.1.1,he.1.2.1,he.2,hl,he.1.1.2.1,he.1.2.2.1⟩,he.1⟩
    rw [tsum_eq_single l,yes he,yes h]
    exact fun _ hn => no fun hh => (Set.disjoint_left.mp (distinct_shells U a d μ B K i k hn)) hh.1 h.1
  rw [no he]
  symm
  exact tsum_eq_zero_iff.mpr fun _ => no fun hh => he ⟨hh.2,hh.1.2.2.1⟩

lemma time_separates (h : Candidates a j o.1 S) (hi : occurs a j i o.1) (hk : occurs a j k o.1)
    (ht : (slot a j i o).1 = (slot a j k o).1) : i = k :=
  slot_injective h hi hk (h.time (slot_mem h hi).1 (slot_mem h hk).1 ht)

lemma rank_product (h : Candidates a U.j o.1 S) (d μ B K H i k) :
    flag (rankHit U a d μ B K H i o) * flag (rankHit U a d μ B K H k o) =
      (if i = k then flag (rankHit U a d μ B K H k o) else 0) +
      (oriented U a d μ B K H i k o + oriented U a d μ B K H k i o) := by
  by_cases hi : i = k
  · subst k
    by_cases h' : rankHit U a d μ B K H i o <;> simp [oriented,flag,h']
  rw [ite_eq_right hi,zero_add,← flag_and,oriented,oriented]
  by_cases he : rankHit U a d μ B K H i o ∧ rankHit U a d μ B K H k o
  · rw [yes he]
    rcases lt_trichotomy (slot a U.j i o).1 (slot a U.j k o).1 with ht|ht|ht
    · rw [yes ⟨he,ht⟩,no (fun hh => ht.not_gt hh.2),add_zero]
    · exact (hi (time_separates h he.1.1 he.2.1 ht)).elim
    rw [no (fun hh => ht.not_gt hh.2),yes ⟨And.symm he,ht⟩,zero_add]
  rw [no he,no (fun hh => he hh.1),no (fun hh => he (And.symm hh.1)),add_zero]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.class_partition
#print axioms StableHeat.Cut.Ranked.time_separates
#print axioms StableHeat.Cut.Ranked.rank_product

