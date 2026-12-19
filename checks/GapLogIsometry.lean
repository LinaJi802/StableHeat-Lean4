import checks.LocalLogIntegral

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

omit M R hc hi [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma shorten_energy (ht : Cutoff ℱ T τ) (hle : ∀ w, τ w ≤ σ w)
    (hk : Integrable (bracket ρ (paidUntil σ I)) (roll Q a 0 T)) :
    Integrable (bracket ρ (paidUntil τ I)) (roll Q a 0 T) := by
  rw [cut_bracket] at hk ⊢
  have he : paidUntil τ (bracket ρ I) = paidUntil τ (paidUntil σ (bracket ρ I)) := by
    funext q
    by_cases h : q.2.1 ≤ τ q.1
    · simp [paidUntil,h,h.trans (hle _)]
    simp [paidUntil,h]
  rw [he,← active_fee]
  exact (ht.active Q).carry le_rfl le_rfl hk

theorem GapModel.gap_terminal
    (hk : Integrable (bracket ρ₁ (onBand s σ (realLog ρ))) (roll Hʳ a 0 T)) :
    TerminalIntegral Hʳ N T ρ₁
      (residualAt a (logPart s X) (after s (logBill ρ ρ₁)) σ)
      (onBand s σ (realLog ρ)) := by
  have := M.local_prob R hc hi
  have S := M.shift R hc hi
  have he : ∀ᵐ w ∂Hʳ, ∀ᶠ n in atTop, sliceTimes T c σ X n w = σ w :=
    S.history.ac.ae_le (M.exhaust R.cut c)
  have hl : ∀ n w, sliceTimes T c σ X n w ≤ σ w := fun _ _ => min_le_left _ _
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
  apply TerminalIntegral.localize S.tilted he hl hk
  intro n
  have h := (M.shield R.cut hc hi n).ac S.history.ac
  exact h.log_integral hg S.tilted hx R.beginAt hp (shorten_energy h.cut (hl n) hk)

theorem GapModel.gap_norm
    (hk : Integrable (bracket ρ₁ (onBand s σ (realLog ρ))) (roll Hʳ a 0 T)) :
    IsometryAt Hʳ
      (residualAt a (logPart s X) (after s (logBill ρ ρ₁)) σ)
      (fun w => built (pace a (bracket ρ₁ (after s (realLog ρ)))) (σ w) w) := by
  have := M.local_prob R hc hi
  exact TerminalIntegral.local_norm (M.shift R hc hi).tilted R.cut (M.gap_terminal R hc hi hk)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.shorten_energy
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.gap_norm

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.gap_terminal

