import checks.SpanMultiplier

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

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable {k : ℝ} {Z Z' : Ω → ℝ → ℝ}

variable {w : Ω} {f g : ℝ → ℝ}
local notation "θ" => age k t
local notation "λ₁" => fun x => t+k-age k t x
local notation "D₀" => withinSpan (θ u) τ R

variable {b l : ℝ} {Φ Ψ : (ℝ → ℝ) → ℝ → ℝ}
  {A₀ : ℝ × ℝ × ℝ → ℝ} {j : ℝ → ℝ}
local notation "S₀" => withinSpan (θ u) τ (unitsRate k t R)
local notation "A₁" => convertRate k t u τ R A₀
local notation "A₂" => withinSpan (θ u) τ A₁

structure CostCurve (R : Ω × ℝ → ℝ) (w : Ω) (k t u l v : ℝ) (j : ℝ → ℝ) : Prop where
  reads : ReadsCost R w k t u v j
  time : v ≤ l
  int : IntegrableOn j (Ioc u v)
  nn : ∀ᵐ r ∂volume.restrict (Ioc u v), 0 ≤ j r

theorem WeightRule.lift [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hw : WeightRule u l b Φ Ψ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hk : 0 < k) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (C₀ : Balance N Q T ρ) (hc : Cutoff ℱ T τ)
    (he : ∀ᵐ w ∂Q, τ w = θ (σ w)) (hm : Timed ℱ R)
    (hr : ∀ᵐ w ∂Q, CostCurve R w k t u l (σ w) (Z w)) :
    ∃ V E, StoppedLaw Q N T ρ τ V V E 0 ∧
      ∀ᵐ w ∂Q, MultiplierOn w a k t u (σ w) V E (Φ (Z w)) (Ψ (Z w)) := by
  obtain ⟨A,h₀,h₁⟩ := hw.formula
  have h₂ := ((hm.convert hc h₀ k t u).restrict hc (θ u))
  have h₃ := (hr.and he).mono fun w h => h.1.reads.multiplier ha hk ht hu hw h₁
    h.1.time h.1.int h.1.nn h.2 (hc.range w).2
  exact ⟨_,_,h₂.law ha C₀ hc (h₃.mono fun _ h => h.1) b,h₃.mono fun _ h => h.2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightRule.lift

