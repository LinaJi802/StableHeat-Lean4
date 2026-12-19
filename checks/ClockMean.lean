import checks.ResidualMean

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

theorem StoppedLaw.from_clock [IsFiniteMeasure Q] [IsProbabilityMeasure P]
    (H : StoppedLaw Q N T ρ τ X X₀ D J)
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞)
    (hk : 0 < k) (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : age k t u ∈ Icc (0:ℝ) T)
    (hw : Measurable[ℱ (age k t u)] W) (hw₁ : ∀ᵐ w ∂Q, W w ∈ Icc (0:ℝ) 1)
    (hi : Integrable W' Q) (he : ∀ᵐ w ∂Q, τ w = age k t (σ w))
    (hl : ∀ᵐ w ∂Q, W w ≠ 0 → u < σ w → -C ≤ Z w (σ w))
    (hx : ∀ᵐ w ∂Q, W w ≠ 0 → X (age k t (σ w)) w = Z w (σ w) ∧ X (age k t u) w = Z w u)
    (hF : ∀ᵐ w ∂Q, W w ≠ 0 → FeeOn w a k t u (σ w) (charge ρ D J) (Z' w))
    (hb : ∀ᵐ w ∂Q, W w * ∫ r in Ioc u (σ w), Z' w r ≤ W' w) :
    Centered Q (fun w => W w * fluctuation u (σ w) (Z w) (Z' w)) := by
  have ht' := age_monotone hk ht
  have hw' : Weight ℱ Q (age k t u) W := ⟨hw,1,hw₁.mono fun w e => by
    rw [abs_of_nonneg e.1]; exact e.2⟩
  have hB := (he.and hF).mono fun _ e => tag_from_clock hk ht hu e.1 H.cut e.2
  refine change_mean (H.center hw' hi ?_ C₀ hf hs hw₁ (C := C) ?_) ?_
  · filter_upwards [hB,hb] with w hd hd'
    exact ⟨hd.1,hd.2.trans_le hd'⟩
  · filter_upwards [hx,hl,he] with w hv hh he hw hlt
    rw [he] at hlt ⊢
    rw [(hv hw).1]
    exact hh hw (ht'.lt_iff_lt.mp hlt)
  filter_upwards [hB,hx,he] with w hd hv he
  rw [hd.2]
  by_cases hw₀ : W w = 0
  · simp [observedMove,hw₀]
  rw [read_move hk ht he (hv hw₀).1 (hv hw₀).2,fluctuation,← mul_sub]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.from_clock

