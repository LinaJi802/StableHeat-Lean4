import checks.ClippedProcess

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
lemma after_sub (D : Fee Ω) (s : ℝ) :
    mixFee 1 (-1) D (paidUntil (fun _ => s) D) = after s D := by
  funext q
  rcases lt_or_ge s q.2.1 with h|h
  · simp [mixFee,paidUntil,after,h,h.not_ge]
  simp [mixFee,paidUntil,after,h,h.not_gt]

omit m in
lemma after_cut (D : Fee Ω) (s : ℝ) (τ : Ω → ℝ) :
    after s (paidUntil τ D) = paidUntil τ (after s D) := by
  funext q
  by_cases h : s < q.2.1 <;> by_cases h' : q.2.1 ≤ τ q.1 <;> simp [after,paidUntil,h,h']

lemma Process.tail [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hx : Process Q N T ρ X X₀ D J) (C₀ : Balance N Q T ρ)
    (hs : s ∈ Icc (0:ℝ) T) (hd : MarkReal ℱ D) :
    TerminalIntegral Q N T ρ (fun w => X T w - X s w - debit a T (after s D) w)
      (after s J) := by
  have h := Cutoff.constant hs ℱ
  have ha := hx.affine (hx.stopped h) C₀ 1 (-1)
  rw [after_sub,after_sub] at ha
  apply (ha.compensate C₀ (after_mark hd s)).same
  filter_upwards [held_eq h hx.trace] with w hw
  simp only [net,mix,move,hw,min_eq_left hs.1,min_eq_right hs.2]
  ring

omit m in
lemma cut_revised_zero (τ : Ω → ℝ) (ρ : Ω × Mark → ℝ≥0∞) (J : Fee Ω) :
    paidUntil τ (revised 1 ρ 0 J) = revised 1 ρ 0 (paidUntil τ J) := by
  funext q
  by_cases h : q.2.1 ≤ τ q.1 <;> simp [revised,paidUntil,h]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.after_sub
#print axioms StableHeat.Growth.Sampling.Quadratic.after_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.tail
#print axioms StableHeat.Growth.Sampling.Quadratic.cut_revised_zero

