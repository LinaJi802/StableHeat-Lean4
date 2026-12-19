import checks.DampedStatistic

noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}



theorem holder_transform (ha : a ∈ Ioo (1:ℝ) 2) (hη : η ∈ Ioc (0:ℝ) 1) (hB : 0 ≤ B) :
    ∃ D > 0, ∀ μ : State, mass μ ≤ B → ∀ ε > 0, ∀ t ∈ Icc ε 1, ∀ x,
      transform (diracTest a (pulse a ε) t x) μ -
        transform (diracTest a (2*pulse a ε) t x) μ ≤ D * (ε^ρ₀ * t^(-ρ₀-η)) := by
  obtain ⟨k,hk⟩ := exponent_choice ha hη
  obtain ⟨C,hC,h⟩ := deficit_holder ha hk.1
  obtain ⟨b,hb,hf⟩ := statistic_lower ha
  refine ⟨C * (1+b) * (1+B),by positivity,fun μ hm ε he t ht x => ?_⟩
  have ht' := he.trans_le ht.1
  have hl := pulse_pos a he
  have hn := eval_nn μ (dirac_data ha hl.le ht' x).nn
  have hu := damp_power hn hb.le (spread_nn μ a x (1/2) ht') (hf μ ε he t ht.1 x) hk.1
  obtain ⟨h₁,h₂⟩ := h μ ε he t ht.1 x
  refine (pulse_gap ha hl.le ht' μ x).trans
    ((mul_le_mul_of_nonneg_left (h₁.trans h₂) (exp_pos _).le).trans ?_)
  rw [mul_left_comm (exp _),← mul_assoc (exp _)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hu (mass_power hk ⟨ht',ht.2⟩ hm) (rpow_nonneg
      (mul_nonneg (rpow_nonneg ht'.le _) (mass_nn μ)) _) (by positivity))
    (show 0 ≤ C*(ε/t)^ρ₀ by positivity)).trans_eq ?_
  rw [div_rpow he.le ht'.le,rpow_sub ht',rpow_neg ht'.le,rpow_neg ht'.le]
  ring

end StableHeat.Selection

#print axioms StableHeat.Selection.holder_transform

