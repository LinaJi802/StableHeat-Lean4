import StableHeat.Randomized.Greedy

/-! The rank-depth recursion is exactly the ordered greedy algorithm. Earlier costs imply the pathwise packing estimate. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}


open Classical in
def selected (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (ω : World) (u : Coins) (S : Finset Mark) :=
  S.filter (accepted U a d μ B K ω u)

open Classical in
lemma mem_selected : p ∈ selected U a d μ B K ω u S ↔ p ∈ S ∧ accepted U a d μ B K ω u p :=
  Finset.mem_filter

lemma flag_support {p q : Prop} {b : ℝ≥0∞} (h : flag p * b ≠ 0) (hp : p → q) : q := by
  by_contra hn
  exact h (by rw [no (mt hp hn),zero_mul])

namespace Candidates
variable (h : Candidates a U.j ω S)
include h

lemma stage_eq (d μ B K u n p) (hn : index a U.j ω p < n) :
    stage U a d μ B K ω u n p ↔ offer U a d μ ω u p ∧
      spent U a d μ B K ω u p ≤ ENNReal.ofReal K := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ hn).elim
    | succ k =>
      have he : (∫⁻ q, flag (stage U a d μ B K ω u k q)*price B (weight a U.j) q p ∂N ω) =
          spent U a d μ B K ω u p := by
        rw [h.total (fun _ hb => flag_support hb (fun hx => (stage_offer hx).1)),spent,
          h.total (fun _ hb => flag_support hb (fun hx => (accepted_offer hx).1))]
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases le_or_gt p.1 q.1 with ht|ht
        · rw [price_zero _ _ ht,mul_zero,mul_zero]
        have hk := (h.index_lt hq ht).trans_le (Nat.le_of_lt_succ hn)
        have hi := ih k (Nat.lt_succ_self _) q hk
        have hj := ih _ (Nat.succ_lt_succ hk) q (Nat.lt_succ_self _)
        exact congrArg (· * price B (weight a U.j) q p) (flag_eq (hi.trans hj.symm))
      rw [stage,he]

lemma greedy (d μ B K u p) :
    accepted U a d μ B K ω u p ↔ offer U a d μ ω u p ∧
      spent U a d μ B K ω u p ≤ ENNReal.ofReal K :=
  h.stage_eq _ _ _ _ _ _ _ (Nat.lt_succ_self _)

lemma spent_eq (d μ B K u p) :
    spent U a d μ B K ω u p =
    ∑ q ∈ selected U a d μ B K ω u S, price B (weight a U.j) q p := by
  rw [spent,h.total (fun _ hb => flag_support hb (fun hx => (accepted_offer hx).1)),
    selected,Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : accepted U a d μ B K ω u q
  · simp [hq,flag]
  simp [hq,flag]

lemma accepted_iff (d μ B K u p) :
    accepted U a d μ B K ω u p ↔ offer U a d μ ω u p ∧
    (∑ q ∈ selected U a d μ B K ω u S, price B (weight a U.j) q p) ≤ ENNReal.ofReal K := by
  rw [h.greedy,h.spent_eq]

lemma packed (d μ B K u) :
    Packed B K (weight a U.j) (selected U a d μ B K ω u S) := by
  refine ⟨fun _ hp _ hq => h.time (mem_selected.mp hp).1 (mem_selected.mp hq).1,?_,?_⟩
  · intro p hp
    have hb := (h.hit (mem_selected.mp hp).1).1
    exact ⟨box_time hb,box_space hb⟩
  intro p hp
  exact ((h.accepted_iff d μ B K u p).mp (mem_selected.mp hp).2).2

end Candidates

end Randomized
end StableHeat.Selection

