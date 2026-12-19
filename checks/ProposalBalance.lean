import checks.ScoreByConvergence
import checks.OfferIdentification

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



def proposedWeight (U : Rule) (a d : ℝ) (μ : State) :=
  ENNReal.ofReal (weight a U.j) * number a (offer U a d μ)

lemma proposedWeight_eq (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (U d μ) :
    proposedWeight U a d μ = ENNReal.ofReal (weight a U.j) *
      (ENNReal.ofReal (2 * intensityBand a U.j) * scoreMean U a d μ) := by
  rw [proposedWeight,number_proposed ha hl,propose_mean ha]

lemma band_intensity (ha : a ∈ Ioo (1:ℝ) 2) (j : ℕ) :
    2 * intensityBand a j =
      2 * rate a * grid j ^ (-(3/2):ℝ) * grid j ^ (1-Lambda a) := by
  have ha' := zero_lt_one.trans ha.1
  unfold intensityBand factor radius width rate
  rw [← rpow_mul (grid_pos _).le,show 3/(2*a)*(-a) = -(3/2) by field_simp]
  ring

lemma balance_exponents (a : ℝ) (j : ℕ) :
    weight a j * grid j ^ (-(3/2):ℝ) * grid j ^ (1-Lambda a) * rarity a j = 1 := by
  have hg := grid_pos j
  unfold weight rarity ρ
  rw [← rpow_add hg,← rpow_add hg,← rpow_add hg,
    show StableHeat.p a + -(3/2) + (1-Lambda a) + (Lambda a + 1/2 - StableHeat.p a) = 0
      by ring,rpow_zero]

theorem proposedWeight_lower (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1)
    (hs : ENNReal.ofReal (c * rarity a U.j) ≤ scoreMean U a d μ) :
    ENNReal.ofReal (2*c*rate a) ≤ proposedWeight U a d μ := by
  rw [proposedWeight_eq ha hl]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right hs _) _)
  rw [← ENNReal.ofReal_mul (mul_pos two_pos (intensityBand_pos ha _)).le,
    ← ENNReal.ofReal_mul (weight_pos ..).le,band_intensity ha]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  linear_combination -2*c*rate a * balance_exponents a U.j

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.proposedWeight_eq
#print axioms StableHeat.Selection.Randomized.band_intensity
#print axioms StableHeat.Selection.Randomized.balance_exponents
#print axioms StableHeat.Selection.Randomized.proposedWeight_lower

