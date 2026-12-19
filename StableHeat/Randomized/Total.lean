import StableHeat.Randomized.Trade

/-! A uniform bound for the expected sum of pair costs in terms of the expected number proposed. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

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


lemma trade_total (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (U : Rule) (μ) (hf : Affordable a d B C (widened U)) :
    ENNReal.ofReal (floorValue (relax U.H))*pairs a (trade U a d μ B) ≤
      ENNReal.ofReal (2*C*rate a)*proposed U a d μ := by
  rw [pairs_eq _ (mtrade U a d μ B) (fun _ _ => trade_zero U _ _ _ _ _ le_rfl),proposed,
    counts_eq _ (X := fun ω p => ENNReal.ofReal (chance U a d μ ω p))
      (mchance U a d μ measurable_fst measurable_snd).ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (2*C*rate a)) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono (trade_mean ha hd U μ B p)).trans ?_
  have hm : Measurable (fun z : Mark × World =>
      ENNReal.ofReal (chance U a d μ z.2 p)*tax a d U.j B p (post a d μ z.2 p) z.1) :=
    (mchance U _ _ _ measurable_snd measurable_const).ennreal_ofReal.mul
      (mtax _ _ _ _ _ (mpost _ _ _ measurable_snd measurable_const) measurable_fst)
  rw [lintegral_lintegral_swap (f := fun q ω =>
        ENNReal.ofReal (chance U a d μ ω p)*tax a d U.j B p (post a d μ ω p) q) hm.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [(widened U).score_eq a d μ p.1] with ω he
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,chance_current,mul_comm (ENNReal.ofReal (2*C*rate a))]
  by_cases h : 0 < chance U a d μ ω p
  · obtain ⟨hp,hs⟩ := chance_pos h
    have hh := (he p.2.1).mp hs
    exact mul_le_mul_right (hf _ hh.2 p hp _ (pre_nn ..) hh) _
  simp [ENNReal.ofReal_of_nonpos (le_of_not_gt h)]

end Randomized
end StableHeat.Selection

