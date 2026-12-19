import checks.CompensatedTail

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

variable {ε : ℝ} {Q' : Measure Ω}

omit m in
lemma stepAt_cut (ε T : ℝ) (τ : Ω → ℝ) (X X₀ : Track Ω) (J : Fee Ω) :
    stepAt ε (heldAt T τ X X₀) (paidUntil τ J) = paidUntil τ (stepAt ε X₀ J) := by
  funext q
  rcases le_or_gt q.2.1 (τ q.1) with h|h
  · simp [stepAt,pastValue,paidUntil,heldAt,h,h.not_gt]
  simp [stepAt,logStep,paidUntil,h.not_ge]

omit m in
lemma stepBill_cut (ρ : Ω × Mark → ℝ≥0∞) (ε T : ℝ) (τ : Ω → ℝ) (X X₀ : Track Ω)
    (J : Fee Ω) :
    stepBill ρ ε (heldAt T τ X X₀) (paidUntil τ J) = paidUntil τ (stepBill ρ ε X₀ J) := by
  funext q
  rw [stepBill,stepAt_cut]
  rcases le_or_gt q.2.1 (τ q.1) with h|h
  · simp [stepBill,pastValue,paidUntil,heldAt,h,h.not_gt]
  simp [paidUntil,h.not_ge]

lemma Shield.ac (h : Shield Q ℱ T τ X X₀ δ) (ha : Q' ≪ Q) :
    Shield Q' ℱ T τ X X₀ δ :=
  ⟨h.cut,h.pos,ha.ae_le h.start,ha.ae_le h.lower,ha.ae_le h.before⟩

theorem Shield.floor_process [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : Shield Q ℱ T τ X X₀ δ)
    (C₀ : Balance N Q T ρ) (hx : Process Q N T ρ X X₀ (revised 1 ρ 0 J) J)
    (he : 0 < ε) (hd : 2*ε ≤ δ) :
    Process Q N T ρ (act (floorLog ε) (held T τ X))
      (act (floorLog ε) (heldAt T τ X X₀))
      (paidUntil τ (stepBill ρ ε X₀ J)) (paidUntil τ (stepAt ε X₀ J)) := by
  rw [← stepAt_cut ε T τ X,← stepBill_cut ρ ε T τ X]
  have hg := hx.stopped h.cut
  rw [cut_revised_zero] at hg
  apply Process.clipped C₀ hg he
  filter_upwards [held_eq h.cut hx.trace,h.lower] with w hw hh l r hl hle _
  rw [hw,hw]
  rcases lt_or_ge l (τ w) with h|h
  · exact Or.inl ((min_eq_left h.le).symm ▸ hd.trans (hh l ⟨hl,h⟩))
  right
  rw [min_eq_right (h.trans hle),min_eq_right h]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.stepAt_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.stepBill_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.Shield.ac
#print axioms StableHeat.Growth.Sampling.Quadratic.Shield.floor_process

