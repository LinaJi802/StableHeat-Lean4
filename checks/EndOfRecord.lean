import checks.NaturalHistory
import checks.ShareDisintegration

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Growth
variable {m₀ : ℝ} {H : Twin N μ η X Y u v} [IsProbabilityMeasure P]
  {I Z : Type*} [MeasurableSpace I] [MeasurableSpace Z] {B : Ω → I} {V : Ω → Z}
  {f : I → ℝ} {g : Z → ℝ}
local notation "Q₀" => shifted P X Y m₀

namespace Zoom
variable (D : Zoom a)

/-- Interpret the last point of the unit record in original mass units. -/
def lastBalance (R : Record) : ℝ := (mass (R.1 1) - mass (R.2.1 1))/D.weight

lemma lastBalance_read : Measurable D.lastBalance :=
  ((Twin.mass_meas.comp ((measurable_pi_apply 1).comp measurable_fst)).sub
    (Twin.mass_meas.comp ((measurable_pi_apply 1).comp measurable_snd.fst))).div_const _

def fragment (N : Noise a P ℱ) (X Y : Path Ω) : Ω → Record :=
  past 1 ∘ encode (D.noise N) (D.path X) (D.path Y)

lemma fragment_read (H : Twin N μ η X Y u v) :
    Measurable[ℱ (D.S+D.h)] (D.fragment N X Y) := by
  have ht := past_encode (D.noise N) (D.observed H.high.adapted)
    (D.observed H.low.adapted) zero_le_one
  change Measurable[ℱ (D.clock 1)] _ at ht
  rw [D.clock_one] at ht
  exact ht

omit [IsProbabilityMeasure P] in
lemma fragment_last (N : Noise a P ℱ) (X Y : Path Ω) :
    capital X Y (D.S+D.h) = D.lastBalance ∘ D.fragment N X Y := by
  funext w
  have he := D.capital_eq X Y 1 w
  rw [D.clock_one] at he
  simp only [fragment,lastBalance,comp_apply,past,cutSheet,encode,recordState,
    Rat.cast_one,le_refl,ite_true,max_eq_left zero_le_one]
  exact (show capital X Y (D.S + D.h) w =
      capital (D.path X) (D.path Y) 1 w / D.weight by
    rw [he,mul_div_cancel_left₀ _ D.weight_pos.ne'])

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.lastBalance_read
#print axioms StableHeat.Restart.Zoom.fragment_read
#print axioms StableHeat.Restart.Zoom.fragment_last

