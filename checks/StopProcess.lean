import checks.StopMean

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

omit m in
lemma cut_bracket (ρ : Ω × Mark → ℝ≥0∞) (τ : Ω → ℝ) (J : Fee Ω) :
    bracket ρ (paidUntil τ J) = paidUntil τ (bracket ρ J) := by
  funext q
  by_cases h : q.2.1 ≤ τ q.1 <;> simp [bracket,impulse,paidUntil,h]

omit m in
lemma cut_square (ρ : Ω × Mark → ℝ≥0∞) (T : ℝ) (τ : Ω → ℝ) (X X₀ : Track Ω) (D J : Fee Ω) :
    secondBill ρ (heldAt T τ X X₀) (paidUntil τ D) (paidUntil τ J) =
      paidUntil τ (secondBill ρ X₀ D J) := by
  funext q
  unfold secondBill
  rw [cut_bracket]
  rcases le_or_gt q.2.1 (τ q.1) with h | h
  · simp [pastValue,heldAt,paidUntil,h,h.not_gt]
  · simp [paidUntil,h.not_ge]

/-- Optional stopping for conditional drift and bracket, retaining the jump at the stop. -/
theorem Process.stopped [IsFiniteMeasure Q] (h : Process Q N T ρ X X₀ D J)
    (hc : Cutoff ℱ T τ) :
    Process Q N T ρ (held T τ X) (heldAt T τ X X₀) (paidUntil τ D) (paidUntil τ J) := by
  refine ⟨Trace.stopped hc h.trace,h.points.heldAt hc,Mean.stopped hc h.trace h.mean,?_,?_⟩
  · rw [cut_bracket,← active_fee]
    exact (hc.active Q).carry le_rfl le_rfl h.energy
  rw [cut_square]
  apply (Mean.stopped hc h.trace.square h.square).same
  filter_upwards [held_eq hc h.trace,held_eq hc h.trace.square] with w he hs s _
  rw [hs]
  simp only [mainSquare,he]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Process.stopped

