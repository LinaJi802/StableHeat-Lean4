import checks.ZoomPair
import checks.RandomGain

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}

omit m in
lemma capital_eq (X Y : Path Ω) (t w) :
    capital (D.path X) (D.path Y) t w = D.weight * capital X Y (D.clock t) w := by
  rw [capital,capital,mul_sub]
  exact congrArg₂ (· - ·) (D.state_mass _) (D.state_mass _)

omit m in
lemma weighted_eq (X Y : Path Ω) (b) :
    weighted (D.path X) (D.path Y) b 0 1 =
      fun w => D.weight * weighted X Y b D.S (D.S+D.h) w := by
  funext w
  simp only [weighted,gainStep,capped,D.capital_eq,D.clock_zero,D.clock_one,
    mul_div_mul_left _ _ D.weight_pos.ne',mul_assoc]

variable [IsProbabilityMeasure P]

theorem lower (H : Twin N μ η X Y u v) (ht : D.S+D.h ≤ 1) (hg : IntervalRule a R L b d)
    (hA : MeasurableSet[ℱ D.S] A)
    (he : ∀ w ∈ A, Admissible d R (D.state (X D.S w)) (D.state (Y D.S w))) :
    L * (∫ w in A, capital X Y D.S w ∂P) ≤ ∫ w in A, weighted X Y b D.S (D.S+D.h) w ∂P := by
  have hs : D.S ≤ D.S+D.h := le_add_of_nonneg_right D.hh.le
  have h₀ : MeasurableSet[D.filtration ℱ 0] A := by
    change MeasurableSet[ℱ (D.clock 0)] A
    rw [D.clock_zero]
    exact hA
  have hi : Integrable (capital (D.path X) (D.path Y) 0) P := by
    simp only [show capital (D.path X) (D.path Y) 0 =
        fun w => D.weight * capital X Y D.S w from funext fun w => by
          rw [D.capital_eq,D.clock_zero]]
    exact (H.cap_int ⟨D.hS,hs.trans ht⟩).const_mul D.weight
  have hj : Integrable (weighted (D.path X) (D.path Y) b 0 1) P := by
    rw [D.weighted_eq]
    exact (H.step_int D.hS hs ht hg.bound.le).const_mul D.weight
  have hh := (D.randomTwin H ht).lower hg h₀ (by simpa only [path,D.clock_zero] using he) hi hj
  simp only [D.capital_eq,D.clock_zero,D.weighted_eq,integral_const_mul] at hh
  rw [mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh D.weight_pos

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.capital_eq
#print axioms StableHeat.Restart.Zoom.weighted_eq
#print axioms StableHeat.Restart.Zoom.lower

