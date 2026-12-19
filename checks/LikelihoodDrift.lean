import checks.LocalTerminal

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

def likeDrift (ρ ρ' : Ω × Mark → ℝ≥0∞) (s : ℝ) (E : Fee Ω) :=
  revised ρ ρ' (compRate ρ (likeJump s E)) (likeJump s E)

omit m in
lemma likeDrift_cut (ρ ρ' : Ω × Mark → ℝ≥0∞) (s : ℝ) (τ : Ω → ℝ) (E : Fee Ω) :
    revised ρ ρ' (compRate ρ (effLog s τ E)) (effLog s τ E) =
      paidUntil τ (likeDrift ρ ρ' s E) := by
  funext q
  by_cases h : q.2.1 ≤ τ q.1 <;> simp [revised,likeDrift,effLog,compRate,paidUntil,h]

lemma compRate_mark (h : MarkTest ℱ ρ) (hi : MarkReal ℱ I) :
    MarkReal ℱ (compRate ρ I) :=
  (mark_rate h).mul ((hi.add (MarkReal.const ℱ 1)).sub (hi.unary Real.measurable_exp))

lemma likeDrift_mark (h : MarkTest ℱ ρ) (h' : MarkTest ℱ ρ')
    (he : MarkReal ℱ E) (s : ℝ) : MarkReal ℱ (likeDrift ρ ρ' s E) :=
  revised_test h h' (compRate_mark h (like_mark he s)) (like_mark he s)

lemma Shift.signature [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    {Q' : Measure Ω} [IsFiniteMeasure Q']
    (S : Shift Q Q' N T ρ ρ' L L₀ I)
    (M : GapModel Q N T ρ X X₀ Y Y₀ J K E) (h : Shield Q ℱ T τ X X₀ δ)
    (R : Ceiling Q N T s τ X Y E B) :
    TerminalIntegral Q' N T ρ'
      (residualAt a (signedLog N s X Y E) (likeDrift ρ ρ' s E) τ)
      (paidUntil τ (likeJump s E)) := by
  have h₀ := M.signature h R
  have hx := S.process h₀ (compRate_mark M.balance.meas h₀.points.mark)
  rw [likeDrift_cut] at hx
  apply (hx.compensate S.tilted
    (h.cut.mark (likeDrift_mark M.balance.meas S.tilted.meas M.mark s))).same
  filter_upwards [S.history.ac.ae_le (M.signature_path h R)] with w hw
  rw [net,move,hw,hw,min_eq_right (h.cut.range w).2,min_eq_left (h.cut.range w).1,
    signedLog_quiet N X Y E R.beginAt.1,sub_zero,debit_cut h.cut]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.likeDrift_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.likeDrift_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.signature

