import checks.TransferMean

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

variable {Q' : Measure Ω} {ρ' : Ω × Mark → ℝ≥0∞} {Z : ℝ → Ω → ℝ≥0∞}
  {Z₀ : Track Ω} {p : Mark} {F₀ : Ω × Mark → ℝ≥0∞}

lemma second_meas (hr : MarkTest ℱ ρ) (hx : Earlier ℱ X₀)
    (hd : MarkReal ℱ D) (hj : MarkReal ℱ J) :
    MarkReal ℱ (secondBill ρ X₀ D J) := by
  have he := (MarkReal.const ℱ 2).mul (hx.mark.mul hd)
  exact he.add ((mark_rate hr).mul (hj.unary (f := fun x => x ^ 2)
    (measurable_id'.pow_const 2)))

omit m in
lemma revised_square (ρ ρ' : Ω × Mark → ℝ≥0∞) (X₀ : Track Ω) (D J : Fee Ω) :
    revised ρ ρ' (secondBill ρ X₀ D J) (sqJump X₀ J) =
      secondBill ρ' X₀ (revised ρ ρ' D J) J := by
  funext q
  unfold revised secondBill sqJump bracket impulse
  ring

theorem Shift.process [IsProbabilityMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (S : Shift Q Q' N T ρ ρ' L L₀ I)
    (hx : Process Q N T ρ X X₀ D J) (hd : MarkReal ℱ D) :
    Process Q' N T ρ' X X₀ (revised ρ ρ' D J) J := by
  have hm := S.mean hx hd
  have hs := S.mean (hx.squared S.balance)
    (second_meas S.balance.meas hx.trace.past hd hx.points.mark)
  rw [revised_square] at hs
  have hv := hx.trace.ac S.history.ac
  refine ⟨hv,hx.points.ac S.history.ac,hm,?_,hs⟩
  have hi := hs.int.sub ((hv.carry le_rfl le_rfl hm.int).const_mul 2)
  refine hi.congr (ae_of_all _ fun q => ?_)
  simp only [Pi.sub_apply,secondBill,add_sub_cancel_left]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.revised_square
#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.process

