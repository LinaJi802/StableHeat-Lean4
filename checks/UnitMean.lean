import checks.WindowPaths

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

lemma StoppedLaw.unit_clock [IsFiniteMeasure Q] [IsProbabilityMeasure P]
    (H : StoppedLaw Q N T ρ τ X X₀ D J)
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞)
    (hk : 0 < k) (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : age k t u ∈ Icc (0:ℝ) T)
    (he : ∀ᵐ w ∂Q, τ w = age k t (σ w))
    (hx : ∀ w v, X (age k t v) w = Z w v)
    (hF : ∀ᵐ w ∂Q, 0 ≤ Z w (σ w) ∧ FeeOn w a k t u (σ w) (charge ρ D J) (Z' w) ∧
      (∫ r in Ioc u (σ w), Z' w r) ≤ B) :
    Centered Q (fun w => fluctuation u (σ w) (Z w) (Z' w)) := by
  have hx' : ∀ᵐ w ∂Q, (1:ℝ) ≠ 0 → X (age k t (σ w)) w = Z w (σ w) ∧
      X (age k t u) w = Z w u := ae_of_all _ fun _ _ => ⟨hx _ _,hx _ _⟩
  have hp := H.from_clock (Z' := Z') (Z := Z) (C := 0) C₀ hf hk ht hu hs
    (W := fun _ => 1) measurable_const (ae_of_all _ fun _ => ⟨zero_le_one,le_rfl⟩)
    (integrable_const B) he (hF.mono fun _ h _ _ => by rw [neg_zero];exact h.1) hx'
    (hF.mono fun _ h _ => h.2.1) (hF.mono fun _ h => by rw [one_mul];exact h.2.2)
  simpa only [one_mul] using hp

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.unit_clock

