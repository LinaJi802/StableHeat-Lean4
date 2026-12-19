import StableHeat.Randomized.Value

/-! Positive lower bound for the ordinary real expectation of the sum of accepted mass differences. -/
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


namespace Conditions
variable (h : Conditions a d B K U)
include h

lemma finite (μ) : (∫⁻ v, totalMass U a d μ B K v ∂sample a) ≠ ∞ := by
  have hf : (∫⁻ _v, ENNReal.ofReal (major a (relax U.H)*(K+1)) ∂sample a) ≠ ∞ := by simp
  refine ne_top_of_le_ne_top hf (lintegral_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates h.ha U.j),
    Measure.quasiMeasurePreserving_snd.ae in_range] with v hw hu
  obtain ⟨S,hc⟩ := hw
  exact h.path_bound hc hu μ

lemma integrable (μ) : Integrable (value U a d μ B K) (sample a) :=
  integrable_toReal_of_lintegral_ne_top (mtotalMass ..).aemeasurable (h.finite μ)

lemma lower (μ) : ENNReal.ofReal (lowerJump a (relax U.H)) *
    (ENNReal.ofReal (weight a U.j) * number a (accepted U a d μ B K)) ≤
    ∫⁻ v, totalMass U a d μ B K v ∂sample a := by
  rw [← mul_assoc,← ENNReal.ofReal_mul (lowerJump_pos (zero_lt_one.trans h.ha.1) _).le,
    number,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae in_range] with v hu
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  by_cases hp : accepted U a d μ B K v.1 v.2 p
  · rw [yes hp,one_mul,mul_one]
    exact ENNReal.ofReal_le_ofReal (h.gain hu hp).2.1
  simp [no hp]

lemma expectation (hC : 0 < C) (hf : Affordable a d B C (widened U))
    (hK : K = thresholdCost a (2*C) (relax U.H))
    (hs : ENNReal.ofReal (c * rarity a U.j) ≤ U.total a d μ) :
    lowerJump a (relax U.H) * (c*rate a) ≤ ∫ v, value U a d μ B K v ∂sample a := by
  have hm := mtotalMass U a d μ B K
  unfold value
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm (h.finite μ)),
    ← ENNReal.ofReal_le_iff_le_toReal (h.finite μ),
    ENNReal.ofReal_mul (lowerJump_pos (zero_lt_one.trans h.ha.1) _).le]
  exact (mul_le_mul_right (accepted_weight h.ha h.hl h.hd.1 hC hf hK hs) _).trans (h.lower μ)

lemma interpretation (μ) :
    ∀ᵐ v ∂sample a, ∃ S, Candidates a U.j v.1 S ∧
      (∀ p, p ∈ S ↔ closedBand a U.j p ∧ N v.1 {p} = 1) ∧
      value U a d μ B K v =
        ∑ p ∈ selected U a d μ B K v.1 v.2 S, U.massAt a d μ v.1 p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates h.ha U.j),
    Measure.quasiMeasurePreserving_fst.ae (endpoints (zero_lt_one.trans h.ha.1) U.j),
    Measure.quasiMeasurePreserving_snd.ae in_range] with v hw he hu
  obtain ⟨S,hc⟩ := hw
  refine ⟨S,hc,fun p => ?_,h.value_eq hc hu μ⟩
  rw [hc.mem]
  exact and_congr_left (he p)

end Conditions

end Randomized
end StableHeat.Selection

