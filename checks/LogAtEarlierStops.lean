import checks.PairOfLogLimits
import checks.ContinuousStoppedDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {ρ' : Ω × Mark → ℝ≥0∞}

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable (R : Ceiling Q N T s σ X Y E B) (hc : 0 < c) (hi : ∀ᵐ w ∂Q, c ≤ X 0 w)
include M R hc hi
local notation "Hʳ" => localTilt Q N T s σ X Y E
local notation "β₁" => gainFactor s σ E
local notation "ρ₁" => gainFactor s σ E * ρ

theorem GapModel.like_until (hτ : Cutoff ℱ T τ) (hle : ∀ w, τ w ≤ σ w)
    (hk : Integrable (bracket ρ₁ (effLog s σ E)) (roll Hʳ a 0 T)) :
    TerminalIntegral Hʳ N T ρ₁
      (residualAt a (signedLog N s X Y E) (likeDrift ρ ρ₁ s E) τ)
      (effLog s τ E) := by
  have := M.local_prob R hc hi
  have S := M.shift R hc hi
  have hR := R.reduce hτ hle
  have he : ∀ᵐ w ∂Hʳ, ∀ᶠ n in atTop, sliceTimes T c τ X n w = τ w :=
    S.history.ac.ae_le (M.exhaust hτ c)
  have hl : ∀ n w, sliceTimes T c τ X n w ≤ τ w := fun _ _ => min_le_left _ _
  apply TerminalIntegral.localize S.tilted he hl (shorten_energy hτ hle hk)
  intro n
  have h := M.shield hτ hc hi n
  exact S.signature M h (hR.reduce h.cut (hl n))

theorem GapModel.gap_until (hτ : Cutoff ℱ T τ) (hle : ∀ w, τ w ≤ σ w)
    (hk : Integrable (bracket ρ₁ (onBand s σ (realLog ρ))) (roll Hʳ a 0 T)) :
    TerminalIntegral Hʳ N T ρ₁
      (residualAt a (logPart s X) (after s (logBill ρ ρ₁)) τ)
      (onBand s τ (realLog ρ)) := by
  have := M.local_prob R hc hi
  have S := M.shift R hc hi
  have he : ∀ᵐ w ∂Hʳ, ∀ᶠ n in atTop, sliceTimes T c τ X n w = τ w :=
    S.history.ac.ae_le (M.exhaust hτ c)
  have hl : ∀ n w, sliceTimes T c τ X n w ≤ τ w := fun _ _ => min_le_left _ _
  have hu : roll Hʳ a 0 T ≪ roll Q a 0 T := S.history.ac.prod Measure.AbsolutelyContinuous.rfl
  have hg : ∀ᵐ q ∂roll Hʳ a 0 T, multiplicativeGap X₀ J ρ q :=
    hu.ae_le (M.rule.mono fun _ h => ⟨Update.pos h,Update.first h⟩)
  have hp : ∀ᵐ w ∂Hʳ, ∀ r ∈ Icc (0:ℝ) T, 0 < X r w := by
    filter_upwards [S.history.ac.ae_le M.bound] with w hw r hr
    obtain ⟨_,hd,hh⟩ := hw
    exact hd.trans_le (hh r hr).1
  have hx := S.process M.gap
    (revised_test measurable_const M.balance.meas (MarkReal.const ℱ 0) M.gap.points.mark)
  rw [revise_twice] at hx
  apply TerminalIntegral.localize S.tilted he hl (shorten_energy hτ hle hk)
  intro n
  have h := (M.shield hτ hc hi n).ac S.history.ac
  exact h.log_integral hg S.tilted hx R.beginAt hp (shorten_energy h.cut (fun w => (hl n w).trans (hle w)) hk)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.like_until
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.gap_until

