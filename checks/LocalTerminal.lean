import checks.CompensatedIsometry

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

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {ζ : ℕ → Ω → ℝ}
def residualAt (a : ℝ) (X : Track Ω) (D : Fee Ω) (σ : Ω → ℝ) (w : Ω) :=
  X (σ w) w - built (pace a D) (σ w) w

theorem TerminalIntegral.localize [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hr : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, ζ n w = σ w)
    (hle : ∀ n w, ζ n w ≤ σ w)
    (hi : Integrable (bracket ρ (paidUntil σ J)) (roll Q a 0 T))
    (hl : ∀ n, TerminalIntegral Q N T ρ (residualAt a X D (ζ n)) (paidUntil (ζ n) J)) :
    TerminalIntegral Q N T ρ (residualAt a X D σ) (paidUntil σ J) := by
  apply TerminalIntegral.limit C₀ _ _ hl
  · apply JumpLimit.cut hi
    · filter_upwards [roll_event hr a 0 T] with q hq
      filter_upwards [hq] with n hn
      rw [paidUntil,paidUntil,hn]
    intro n
    filter_upwards with q
    by_cases h : q.2.1 ≤ ζ n q.1
    · right
      rw [paidUntil,paidUntil,ite_eq_left h,ite_eq_left (h.trans (hle _ _))]
    left
    exact ite_eq_right h
  filter_upwards [hr] with w hw
  apply tendsto_const_nhds.congr'
  filter_upwards [hw] with n hn
  rw [residualAt,residualAt,hn]

lemma TerminalIntegral.local_norm [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hs : Cutoff ℱ T σ)
    (h : TerminalIntegral Q N T ρ (residualAt a X D σ) (paidUntil σ J)) :
    IsometryAt Q (residualAt a X D σ) (fun w => built (pace a (bracket ρ J)) (σ w) w) := by
  have ht := h.isometry C₀
  rw [cut_bracket,show debit a T (paidUntil σ (bracket ρ J)) = _
    from funext (debit_cut hs a (bracket ρ J))] at ht
  exact ht

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.TerminalIntegral.localize
#print axioms StableHeat.Growth.Sampling.Quadratic.TerminalIntegral.local_norm

