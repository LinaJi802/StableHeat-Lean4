import checks.ShiftedCosts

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

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure Q']

namespace Shift
variable (S : Shift Q Q' N T ρ ρ' L L₀ I)
include S

theorem mean (hx : Process Q N T ρ X X₀ D J) (hd : MarkReal ℱ D) :
    Mean Q' ℱ a T X (revised ρ ρ' D J) := by
  have hp := (S.mart.mul hx S.balance).mean.congr (S.relation X₀ D J)
  have hm := S.revised_meas hd hx.points.mark
  have hi := (history_real S.history S.mart.trace le_rfl le_rfl
    (S.old_nn le_rfl le_rfl) hm hp.int).1
  refine ⟨hi,fun s t hs hst ht W hw => ?_⟩
  obtain ⟨V,hv,he⟩ := bounded_copy hw Q
  rw [value_congr he,bill_congr he,S.endpoint hx.trace hs hst ht hv,
    hp.law s t hs hst ht V hv,S.cost hm hs ht hv (hp.on_span hs ht)]

end Shift

omit [IsFiniteMeasure Q'] in
theorem Process.squared
    (hx : Process Q N T ρ X X₀ D J) (C₀ : Balance N Q T ρ) :
    Process Q N T ρ (mainSquare X) (mainSquare X₀) (secondBill ρ X₀ D J) (sqJump X₀ J) := by
  have h := hx.mul hx C₀
  have he (U : Track Ω) : timesTrack U U = mainSquare U := by
    funext s w
    exact (sq _).symm
  have hj : productMark X₀ X₀ J J = sqJump X₀ J := by
    funext q
    unfold productMark sqJump
    ring
  have hd : productFee ρ X₀ X₀ D J D J = secondBill ρ X₀ D J := by
    funext q
    unfold productFee secondBill bracket impulse
    ring
  rwa [he,he,hj,hd] at h

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.mean
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.squared

