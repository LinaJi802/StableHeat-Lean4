import checks.UniformOnAcceptance
import checks.CoinHistory

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

variable {S : Finset Mark}
lemma prefix_again (i) (u : Coins) : prefixCoins i (prefixCoins i u) = prefixCoins i u := by
  ext k
  by_cases h : k ≤ i <;> simp [prefixCoins,h]

lemma Candidates.stage_prefix (h : Candidates a U.j ω S) (d μ C K u n)
    (hi : index a U.j ω p ≤ i) :
    stage U a d μ C K ω (prefixCoins i u) n p ↔ stage U a d μ C K ω u n p := by
  induction n generalizing p with
  | zero => simp [stage]
  | succ n ih =>
    rw [stage,stage]
    have ho : offer U a d μ ω (prefixCoins i u) p ↔ offer U a d μ ω u p := by
      simp only [offer,prefixCoins,ite_eq_left hi]
    rw [ho]
    refine and_congr_right fun _ => iff_of_eq (congrArg (· ≤ ENNReal.ofReal K) ?_)
    rw [h.total (fun _ hb => flag_support hb (fun hx => (stage_offer hx).1)),
      h.total (fun _ hb => flag_support hb (fun hx => (stage_offer hx).1))]
    refine Finset.sum_congr rfl fun q hq => ?_
    rcases le_or_gt p.1 q.1 with ht|ht
    · rw [price_zero _ _ ht,mul_zero,mul_zero]
    rw [flag_eq (ih ((h.index_lt hq ht).le.trans hi))]

lemma Candidates.accepted_prefix (h : Candidates a U.j ω S) (d μ C K u)
    (hi : index a U.j ω p = i) :
    accepted U a d μ C K ω (prefixCoins i u) p ↔ accepted U a d μ C K ω u p :=
  h.stage_prefix d μ C K u _ hi.le

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.prefix_again
#print axioms StableHeat.Selection.Randomized.Candidates.stage_prefix
#print axioms StableHeat.Selection.Randomized.Candidates.accepted_prefix

