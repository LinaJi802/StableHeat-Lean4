import checks.DisplacedCharge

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



open Function (uncurry)
variable {F G : ℝ → ℝ → ℝ}

def localFees (a B D C : ℝ) :=
  ∀ j, ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ μ : State, mass μ ≤ D → ∀ x : ℝ, |x| ≤ 1/4 →
      Budget region (charge B x (flat a d μ (pulse a (grid j)))) (C*rarity a j)

lemma small_remainder (ha : a ∈ Ioo (1:ℝ) 2) (hr : r ≤ 0) (j : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1,
      Cut.Laplace.residual a (grid j) d ≤ rarity a j * t^r := by
  filter_upwards [(Cut.Laplace.residual_limit ha (grid j)).eventually
    (ge_mem_nhds (rarity_pos a j))] with d hd t ht
  exact le_trans hd (le_mul_of_one_le_right (rarity_pos ..).le
    (one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 hr))

def costOrder (a B : ℝ) := -ρ a (Lambda a)-slack a B

theorem uniform_price (ha : a ∈ Ioo (1:ℝ) 2) (hB : 1 < B)
    (hb : B < 3-2*ρ₀) (hD : 0 ≤ D) :
    ∃ C > 0, localFees a B D (C * integralPrice B (costOrder a B)) := by
  obtain ⟨hk,_,hr,hn⟩ := admissible_slack ha hb
  obtain ⟨C,hC,h⟩ := Cut.Laplace.uniform_by_holder ha hk hD
  refine ⟨C+1,by positivity,fun j => ?_⟩
  filter_upwards [self_mem_nhdsWithin,small_remainder ha hn j] with d hd he μ hm x hx
  have hp := rarity_pos a j
  rw [mul_right_comm]
  refine shifted_charge hB hx hr (flat_meas ..) (fun t y =>
    (flat_mem a d μ (pulse_pos _ (grid_pos j)).le t y).1) (by positivity) ?_
  intro t ht y
  refine (h (grid j) (Mix.grid_mem j) d hd μ hm t ht y).trans ?_
  rw [add_mul,one_mul,add_mul,mul_assoc C]
  exact add_le_add le_rfl (he t ht)

end StableHeat.Selection

#print axioms StableHeat.Selection.small_remainder
#print axioms StableHeat.Selection.uniform_price

