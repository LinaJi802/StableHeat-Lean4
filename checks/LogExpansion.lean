import checks.LocalCombinedDrift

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


open Joint

/-- The same sequence of finite boxes is used in both terms. The terminal
martingales converge in squared mean even after removing localization.
Only the combined predictable drifts are integrated. -/
structure LogLimits (Q : Measure Ω) (N : Noise a P ℱ) (T s : ℝ) (σ : Ω → ℝ)
    (ρ ρ' : Ω × Mark → ℝ≥0∞) (E : Fee Ω) (U V : Ω → ℝ) : Prop where
  first : TerminalIntegral Q N T ρ' U (effLog s σ E)
  second : TerminalIntegral Q N T ρ' V (onBand s σ (realLog ρ))
  mart_r : Tendsto (fun n => ∫ w,
    (compensatedSum N T ρ' (boxFee n (effLog s σ E)) w - U w)^2 ∂Q) atTop (𝓝 0)
  mart_g : Tendsto (fun n => ∫ w,
    (compensatedSum N T ρ' (boxFee n (onBand s σ (realLog ρ))) w - V w)^2 ∂Q) atTop (𝓝 0)
  drift :
    ∃ τ : ℕ → Ω → ℝ, (∀ᵐ w ∂Q, ∀ᶠ k in atTop, τ k w = σ w) ∧
    ∀ k, Cutoff ℱ T (τ k) ∧ (∀ w, τ k w ≤ σ w) ∧
      ∀ D ∈ ({paidUntil (τ k) (likeDrift ρ ρ' s E),onBand s (τ k) (logBill ρ ρ')} :
        Set (Fee Ω)), Integrable D (roll Q a 0 T) ∧
        Tendsto (fun n => ∫ w, |debit a T (boxFee n D) w - debit a T D w| ∂Q)
          atTop (𝓝 0)

variable {ρ' : Ω × Mark → ℝ≥0∞} {U V U' V' : Ω → ℝ}

lemma LogLimits.same (h : LogLimits Q N T s σ ρ ρ' E U V)
    (hu : U =ᵐ[Q] U') (hv : V =ᵐ[Q] V') :
    LogLimits Q N T s σ ρ ρ' E U' V' := by
  refine ⟨h.first.same hu,h.second.same hv,h.mart_r.congr' ?_,h.mart_g.congr' ?_,h.drift⟩
  · exact .of_forall fun n => integral_congr_ae (hu.mono fun _ e => by simp only [e])
  exact .of_forall fun n => integral_congr_ae (hv.mono fun _ e => by simp only [e])

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.LogLimits.same

