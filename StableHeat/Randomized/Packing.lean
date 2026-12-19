import StableHeat.Randomized.Expectation

/-! Lemma 3.5 with the full box, continuous taper, independent uniforms, and greedy acceptance in time order. -/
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


def Packing (a : ℝ) (μ : State) (B η L K c b : ℝ) (H : Bounds) : Prop :=
  ∀ j, ∃ U : Rule, U.H = H ∧ U.η = η ∧ U.L = L ∧ U.j = j ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), Conditions a d B K U ∧
      ENNReal.ofReal (b * rarity a j) ≤ scoreMean U a d μ ∧
      Integrable (value U a d μ B K) (sample a) ∧
      c ≤ (∫ v, value U a d μ B K v ∂sample a) ∧
      ∀ ω S, Candidates a U.j ω S → ∀ u, ∀ p ∈ selected U a d μ B K ω u S, ∀ R > 0,
        (near (selected U a d μ B K ω u S) p R).card * weight a j ≤ K*(2*R)^B

lemma widen_screen (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : Mix.Screened (Joint.Q a) a L η (Joint.canonicalRun ha μ).state
      (Joint.canonicalRun ha μ).field H c) :
    Mix.Screened (Joint.Q a) a L η (Joint.canonicalRun ha μ).state
      (Joint.canonicalRun ha μ).field (relax H) (c/32) := by
  filter_upwards [hs] with v h ht hx j
  have hn := (h ht hx j).trans (measureReal_mono (μ := Joint.Q a) (s₂ :=
    {ω | Pass (relax H) a L η j v.2 ((Joint.canonicalRun ha μ).state v.1 ω)
      ((Joint.canonicalRun ha μ).field v.1 ω v.2)}) (fun _ hp => pass_relax hp))
  have h₀ := measureReal_nonneg (μ := Joint.Q a) (s :=
    {ω | Pass (relax H) a L η j v.2 ((Joint.canonicalRun ha μ).state v.1 ω)
      ((Joint.canonicalRun ha μ).field v.1 ω v.2)})
  linarith

theorem packing (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hB : 1 < B) (hb : B < 3-2*ρ₀) (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ K > 0, ∃ c > 0, ∃ b > 0, ∃ H : Bounds,
      Mix.Screened (Joint.Q a) a L η (Joint.canonicalRun ha μ).state
        (Joint.canonicalRun ha μ).field H b ∧ Packing a μ B η L K c b H := by
  filter_upwards [self_mem_nhdsWithin,Mix.screen ha hμ (Joint.canonicalRun ha μ).solution hη]
    with L hL hs
  obtain ⟨c,hc,H,hs⟩ := hs
  let D := relax (relax H)
  obtain ⟨C,hC,hf⟩ := fees ha hB hb (add_pos D.p₃ (major_pos a D)).le
  let K := thresholdCost a (2*C) D
  have hK := thresholdCost_pos ha (mul_pos two_pos hC) D
  have hg := lowerJump_pos (zero_lt_one.trans ha.1) D
  refine ⟨K,hK,lowerJump a D * (c/32 * rate a),mul_pos hg
    (mul_pos (by positivity) (rate_pos ha)),c/32,by positivity,relax H,widen_screen ha hs,fun j => ?_⟩
  obtain ⟨U,hU,hL',hη',hj,h⟩ := score_mean ha (show 0 < L from hL).le hc hs j
  have hu : Fees a B ((widened U).H.c₃+major a (widened U).H) C := by
    change Fees a B ((relax U.H).c₃+major a (relax U.H)) C
    rw [hU]; exact hf
  have hv : K = thresholdCost a (2*C) (relax U.H) := by rw [hU]
  refine ⟨U,hU,hη',hL',hj,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (mul_pos (small_pos a (relax U.H)) (weight_pos a U.j))),h,affordable ha (widened U) hu]
    with d hd hd' h₁ h₂
  have hw : Conditions a d B K U := ⟨ha,hl,hB,hK,hd,(show d < _ from hd').le⟩
  refine ⟨hw,h₁.trans (score_bound ..),hw.integrable μ,?_,fun ω S hr u p hp R hR => by
    rw [← hj]; exact hw.ball hr hp hR⟩
  rw [← hj] at h₁
  simpa only [hU] using hw.expectation hC h₂ hv h₁

end Randomized
end StableHeat.Selection

