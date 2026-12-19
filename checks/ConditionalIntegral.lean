import checks.UniformAfterJump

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



/-- Conditional price in terms of the integral over elapsed time and displacement.
All proposals use their original configuration. The acceptance threshold is absent. -/
theorem conditional_integral (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1)
    (hB : 1 < B) (hb : B < 3-2*ρ₀) (H : Bounds) :
    ∃ k ∈ Ioc (0:ℝ) 1, B+2*ρ₀+2*k < 3 ∧ ∃ C > 0, ∃ D > 0,
      C * integralPrice B (-ρ₀-k) ≤ D ∧
      ∀ j : ℕ, ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ U : Rule, U.H = H → U.j = j →
        ∀ μ : State, ∀ᵐ v ∂sample a, ∀ i, v ∈ atOffer U a d μ i →
          condLExp (info U a d μ i) (sample a) (laterOffers U a d μ B i) v ≤
            ENNReal.ofReal (C * integralPrice B (-ρ₀-k)) := by
  obtain ⟨hk,hs,hr,hn⟩ := admissible_slack ha hb
  obtain ⟨C,hC,h⟩ := uniform_price ha hB hb
    (show 0 ≤ restartBound a H from (add_pos (relax H).p₃ (major_pos ..)).le)
  let b := 2 * C * rate a / floorValue (relax H)
  have hp : 0 < b := div_pos (mul_pos (mul_pos two_pos hC) (rate_pos ha)) (floorValue_pos _)
  have hi := (Selection.price_finite hB hr).2
  have hd := mul_le_mul_of_nonneg_left hi hp.le
  refine ⟨_,hk,hs,b,hp,_,(mul_pos hp (two_pos.trans_le (price_positive hB hr hn))).trans_le hd,
    hd,fun j => ?_⟩
  filter_upwards [self_mem_nhdsWithin,uniform_affordable ha h j] with d hd' hf U hU hj μ
  have he : feeCap a (C*integralPrice B (costOrder a B)) U =
      b * integralPrice B (-ρ₀-slack a B) := by
    unfold feeCap b costOrder
    rw [hU]
    ring
  rw [← he]
  exact cost_conditional ha hl hd' (hf U hU hj) μ

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.conditional_integral

