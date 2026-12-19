import checks.PrefixMass
import StableHeat.Randomized.Growth

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Mix (grid Bounds)
variable {a d c L η B K β z b : ℝ} {μ : State} {U : Rule}
    {ω : World} {u : Coins} {q : Mark}
local notation "S₀" => seed a d μ U.j (wipe (Prod.fst q) ω) q
local notation "J₀" => deposit a d μ U.j (wipe (Prod.fst q) ω) q
local notation "M₀" => U.massAt a d μ ω q
local notation "V₀" => Cut.state a d μ (Prod.fst q) (wipe (Prod.fst q) ω)
local notation "D₀" => relax U.H

/-- The actual post-insertion lower state satisfies every constraint
in (4.18), with one additive constant independent of the grid depth. -/
theorem accepted_prefixes (hs : Conditions a d B K U) (hL : 0 ≤ U.L)
    (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1) (hp : accepted U a d μ B K ω u q) :
    M₀ ∈ Icc (lowerJump a D₀*grid U.j^p a) (major a D₀*grid U.j^p a) ∧
    ∀ k ≤ U.j, Statement.prefixMass a U.L q.2.1 (S₀).2 k ≤
      U.η * k + ((D₀).C₀ + 2*U.L*major a D₀) := by
  obtain ⟨he,hf⟩ := chance_pos (offer_pos hu (accepted_offer hp))
  have ⟨_,hm,hb⟩ := injection_bounds hs.ha hs.hd (pre_nn ..) hf.1.1 he.2
  refine ⟨hm,fun k hk => ?_⟩
  rw [seed_eq,← Statement.prefix_eq]
  have hx : Mix.ledger a U.L q.2.1 k V₀ ≤ U.η*k+(D₀).C₀ := hf.1.2.2 k hk
  have hg : J₀ ≤ major a D₀*grid U.j^p a := hb
  refine (Cut.ledger_place (one_lt_p hs.ha) hL (Cut.J_nn ..) hg hk V₀ q.2.1).trans ?_
  exact (add_le_add hx le_rfl).trans_eq (add_assoc ..)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.accepted_prefixes

