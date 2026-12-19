import StableHeat.Randomized.Invariant
import StableHeat.Switch.Uniform

/-! The envelope in Proposition 4.3 holds uniformly in the entire accepted history, including the auxiliary coins. -/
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
variable {K G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}

/-- Hold the history fixed, wipe the time slice and insert each of the two quantiles.
The two continuations are run on a fresh common Poisson space. -/
def Envelope (a d : ℝ) (μ : State) (B K β z : ℝ) (U : Rule) :=
  ∀ ω u, (∀ i, u i ∈ Ioo (0:ℝ) 1) → ∀ p, accepted U a d μ B K ω u p →
    let Y₀ := seed a d μ U.j (wipe p.1 ω) p
    let m₀ := U.massAt a d μ ω p
    let Q₀ := Cut.biased a d Y₀.1 Y₀.2 m₀
    let E₀ := Growth.LowerPath (Cut.excess a d Y₀.1 Y₀.2) U.j β z
    Cut.Couple a d Y₀.1 Y₀.2 m₀ ∧ Growth.Pin Y₀.1 Y₀.2 m₀ p.2.1 ∧
      IsProbabilityMeasure Q₀ ∧ Growth.Likely Q₀ (1/5) E₀ ∧ 4/5 ≤ Q₀.real {w | E₀ w}

lemma envelope (μ : State) (B K)
    (hg : Cut.GrowthBound a β U.η U.L (relax U.H).C₀ (lowerJump a (relax U.H))
      (limitSize a (relax U.H)) z) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Conditions a d B K U → Envelope a d μ B K β z U := by
  filter_upwards [hg U.j U.K U.compact] with d h hs ω u hu p hp
  obtain ⟨he,hp'⟩ := chance_pos (offer_pos hu (accepted_offer hp))
  have ⟨_,h₂,h₃⟩ := injection_bounds hs.ha hs.hd (pre_nn ..) hp'.1.1 he.2
  have h₁ : 0 < credit a d μ U.j (wipe p.1 ω) p := hs.gain_pos hu hp
  let D := relax U.H
  have hb : major a D ≤ limitSize a D := le_max_right ..
  have hm := (h₂.2.trans (mul_le_of_le_one_right (major_pos ..).le (weight_le hs.ha _))).trans hb
  have hx : p.2.1 ∈ Icc (-limitSize a D) (limitSize a D) :=
    abs_le.mp ((box_space he.1).trans ((by norm_num : (1:ℝ)/4 ≤ 1).trans (le_max_left ..)))
  have H := h _ hp'.2 p.2.1 hx (deposit a d μ U.j (wipe p.1 ω) p)
    ⟨Cut.J_nn ..,h₃.trans (mul_le_mul_of_nonneg_right hb (weight_pos ..).le)⟩
    _ ⟨h₂.1,hm⟩ hp'.1.2.2
  refine ⟨seed_couple hs.ha hs.hd.1 h₁,seed_pin h₁,?_⟩
  rw [seed_eq]
  let _ := H.1
  exact ⟨H.1,H.2,(show (4:ℝ)/5 ≤ 1-1/5 by norm_num).trans H.2.lower⟩

end Randomized
end StableHeat.Selection

