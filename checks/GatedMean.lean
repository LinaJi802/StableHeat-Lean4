import checks.GatePayment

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

open Classical
variable {event : Ω → Prop}

theorem StoppedLaw.gated [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (H : StoppedLaw Q N T ρ τ X X₀ D J)
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞)
    (hk : 0 < k) (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : θ u ∈ Icc (0:ℝ) T)
    (hw : GateAt Q ℱ (θ u) event)
    (he : ∀ᵐ w ∂Q, τ w = θ (σ w)) (hb : 0 ≤ B)
    (hp : ∀ᵐ w ∂Q, event w → PaymentOn w a k t u (σ w) X (charge ρ D J) (Z w) (Z' w) B) :
    Centered Q (fun w => if event w then fluctuation u (σ w) (Z w) (Z' w) else 0) := by
  obtain ⟨W,hm,hw⟩ := hw
  have h₁ : ∀ᵐ w ∂Q, W w ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hw] with w h
    rw [h]; split <;> simp
  have h₂ : Weight ℱ Q (θ u) W := ⟨hm,1,h₁.mono fun w e => by
    rw [abs_of_nonneg e.1]; exact e.2⟩
  have hx := (hp.and hw).mono fun w h (hw' : W w ≠ 0) =>
    h.1 (by by_contra h₀; exact hw' (h.2.trans (ite_eq_right h₀)))
  have hB := (he.and hx).mono fun w e =>
    tag_from_clock (W := W) hk ht hu e.1 H.cut (fun h => (e.2 h).fee)
  refine change_mean (H.center h₂ (integrable_const B) ?_ C₀ hf hs h₁ (C := 0) ?_) ?_
  · filter_upwards [hB,hp,hw] with w hh hv hw'
    refine ⟨hh.1,hh.2.trans_le ?_⟩
    by_cases h : event w
    · rw [hw',ite_eq_left h,one_mul]; exact (hv h).upper
    rw [hw',ite_eq_right h,zero_mul]; exact hb
  · filter_upwards [he,hx] with w he hx hW hl
    rw [neg_zero]
    exact (hx hW).floor hk ht he hl
  filter_upwards [hB,he,hp,hw] with w hh he hv hw'
  rw [hh.2]
  by_cases h : event w
  · rw [ite_eq_left h]
    exact (hv h).read hk ht he (hw'.trans (ite_eq_left h))
  simp [observedMove,hw',h]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.gated

