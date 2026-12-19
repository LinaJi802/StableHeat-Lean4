import StableHeat.Randomized.Envelope
import StableHeat.Critical

/-! Proposition 4.3 for the same tests and the same greedy packing as in Lemma 3.5. -/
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

def Successful (a : ℝ) (μ : State) (B β η L K c b z : ℝ) (H : Bounds) :=
  ∀ j, ∃ U : Rule, U.H = H ∧ U.η = η ∧ U.L = L ∧ U.j = j ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), Conditions a d B K U ∧
      ENNReal.ofReal (b * rarity a j) ≤ scoreMean U a d μ ∧
      Integrable (value U a d μ B K) (sample a) ∧
      c ≤ (∫ v, value U a d μ B K v ∂sample a) ∧
      (∀ ω S, Candidates a U.j ω S → ∀ u, ∀ p ∈ selected U a d μ B K ω u S, ∀ R > 0,
        (near (selected U a d μ B K ω u S) p R).card * weight a j ≤ K*(2*R)^B) ∧
      Envelope a d μ B K β z U

lemma Successful.packing (h : Successful a μ B β η L K c b z H) :
    Packing a μ B η L K c b H := by
  intro j
  obtain ⟨U,h₁,h₂,h₃,h₄,h⟩ := h j
  refine ⟨U,h₁,h₂,h₃,h₄,?_⟩
  filter_upwards [h] with d hd
  exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1⟩

theorem growth (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hB : 2*p₀ a < B) (hb : B < 3-2*ρ₀) (hβ : p₀ a < β) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ),
      ∃ K > 0, ∃ c > 0, ∃ b > 0, ∃ z > 0, ∃ H : Bounds,
      Mix.Screened (Joint.Q a) a L η (Joint.canonicalRun ha μ).state
        (Joint.canonicalRun ha μ).field H b ∧ Successful a μ B β η L K c b z H := by
  have h₁ : 1 < B := by linarith [one_lt_p ha]
  filter_upwards [self_mem_nhdsWithin,Cut.growth ha (critical_spec.growth_range ha hl).2 hβ]
    with η hη hg
  filter_upwards [hg,packing ha hl hμ h₁ hb (show 0 < η from hη)] with L hg' hp
  obtain ⟨K,hK,c,hc,b,hb',H,hs,hp⟩ := hp
  obtain ⟨z,hz,hz'⟩ := hg' _ (relax H).p₀.le _
    (lowerJump_pos (zero_lt_one.trans ha.1) (relax H)) _ (limitSize_pos a (relax H)).le
  refine ⟨K,hK,c,hc,b,hb',z,hz,H,hs,fun j => ?_⟩
  obtain ⟨U,hU,hη',hL',hj,h⟩ := hp j
  have hG : Cut.GrowthBound a β U.η U.L (relax U.H).C₀ (lowerJump a (relax U.H))
      (limitSize a (relax U.H)) z := by rw [hU,hη',hL']; exact hz'
  refine ⟨U,hU,hη',hL',hj,?_⟩
  filter_upwards [h,envelope μ B K hG] with d h' he
  exact ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1,h'.2.2.2.2,he h'.1⟩

end Randomized
end StableHeat.Selection

