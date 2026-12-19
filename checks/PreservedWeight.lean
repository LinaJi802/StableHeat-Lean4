import checks.RejectedWeight

noncomputable section
namespace StableHeat.Selection.Randomized
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}



lemma positive_supply (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hC : 0 < C) (hf : Affordable a d B C (widened U))
    (hk : 2 * feeCap a C U < K)
    (hs : ENNReal.ofReal (c * rarity a U.j) ≤ scoreMean U a d μ) :
    ENNReal.ofReal (c*rate a) ≤
      ENNReal.ofReal (weight a U.j) * number a (accepted U a d μ B K) := by
  have hu := (proposedWeight_lower ha hl hs).trans (half_survive ha hl hd hC hf hk μ)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr two_pos).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul two_pos.le,← mul_assoc]
  exact hu

theorem Conditions.coupled_mass (h : Conditions a d B K U)
    (hC : 0 < C) (hf : Affordable a d B C (widened U))
    (hk : 2 * feeCap a C U < K)
    (hs : ENNReal.ofReal (c * rarity a U.j) ≤ scoreMean U a d μ) :
    lowerJump a (relax U.H) * (c*rate a) ≤ ∫ v, value U a d μ B K v ∂sample a := by
  have hm := mtotalMass U a d μ B K
  unfold value
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm (h.finite μ)),
    ← ENNReal.ofReal_le_iff_le_toReal (h.finite μ),
    ENNReal.ofReal_mul (lowerJump_pos (zero_lt_one.trans h.ha.1) _).le]
  exact (mul_le_mul_right (positive_supply h.ha h.hl h.hd.1 hC hf hk hs) _).trans (h.lower μ)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.positive_supply
#print axioms StableHeat.Selection.Randomized.Conditions.coupled_mass

