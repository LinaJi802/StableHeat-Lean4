import checks.ConditionalIntegral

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



theorem packing_by_conditioning (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hB : 1 < B) (hb : B < 3-2*ρ₀) (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ K > 0, ∃ c > 0, ∃ b > 0, ∃ H : Bounds,
      Mix.Screened (Joint.Q a) a L η (Joint.canonicalRun ha μ).state
        (Joint.canonicalRun ha μ).field H b ∧ Packing a μ B η L K c b H := by
  filter_upwards [self_mem_nhdsWithin,Mix.screen_by_projection ha hμ
    (Joint.canonicalRun ha μ).solution hη] with L hL hs
  obtain ⟨c,hc,H,hs⟩ := hs
  obtain ⟨C,hC,hf⟩ := uniform_constants ha hB hb H
  let K := 2 * (2*C*rate a / floorValue (relax H)) + 1
  have hp : 0 < 2*C*rate a / floorValue (relax H) :=
    div_pos (mul_pos (mul_pos two_pos hC) (rate_pos ha)) (floorValue_pos _)
  have hK : 0 < K := by unfold K; positivity
  have hg := lowerJump_pos (zero_lt_one.trans ha.1) (relax H)
  refine ⟨K,hK,lowerJump a (relax H) * (c/8*rate a),mul_pos hg
    (mul_pos (by positivity) (rate_pos ha)),c/8,by positivity,H,?_,fun j => ?_⟩
  · filter_upwards [hs] with v hv ht hx j
    exact (mul_le_mul_of_nonneg_right (by linarith : c/8 ≤ c) (rarity_pos a j).le).trans
      (hv ht hx j)
  obtain ⟨R,_,_,_,he⟩ := after_compact ha (show 0 < L from hL).le hc hs j
  let U := restrictRule H L η j R
  have hk : 2 * feeCap a C U < K := lt_add_one _
  refine ⟨U,rfl,rfl,rfl,rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (mul_pos (small_pos a (relax H)) (weight_pos a j))),
    he,uniform_affordable ha hf j] with d hd hd' h₁ h₂
  have hw : Conditions a d B K U := ⟨ha,hl,hB,hK,hd,(show d < _ from hd').le⟩
  exact ⟨hw,h₁,hw.integrable μ,hw.coupled_mass hC (h₂ U rfl rfl) hk h₁,
    fun _ _ hr _ _ h _ hR => hw.ball hr h hR⟩

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.packing_by_conditioning

