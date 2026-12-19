import checks.MixingProof
import checks.Tilt
import StableHeat.Localize.Test

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales
open StableHeat

variable {a ε t h x u b L : ℝ} {f : ℝ → ℝ}

lemma pulse_eq (a ε : ℝ) : Mix.pulse a ε = ε^(1/2-1/(a-1)) := by
  unfold Mix.pulse γ p
  rw [neg_sub]

lemma tilt_eq (a ε u : ℝ) : A a ε u = Mix.tilt a ε u := rfl

lemma A_zero (a ε : ℝ) : A a ε 0 = 0 := by simp [A]

theorem unique_peak (a : ℝ) (he : 0 < ε) :
    A a ε (1/Mix.pulse a ε) = exp (-1) ∧
    ∀ u, u ≠ 1/Mix.pulse a ε → A a ε u < exp (-1) := by
  have hL := Mix.pulse_pos a he
  have h (u) : A a ε u = Mix.pulse a ε * u * exp (-(Mix.pulse a ε * u)) := rfl
  constructor
  · rw [h,mul_one_div,div_self hL.ne',one_mul]
  intro u hu
  have hh : Mix.pulse a ε * u - 1 ≠ 0 := sub_ne_zero.mpr
    (fun e => hu ((eq_div_iff hL.ne').mpr ((mul_comm _ _).trans e)))
  rw [h,← lt_div_iff₀ (exp_pos _),← exp_sub]
  convert! Real.add_one_lt_exp hh using 1 <;> ring_nf

lemma test_eq (a h : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    Mix.test a h f y = h^(-1/(a-1))*f (y/√h) := by
  rw [Mix.test,p,neg_div]

lemma exponential_eq (a x h : ℝ) (f : ℝ → ℝ) (ν : State) :
    exponential a x h f ν = Mix.Z ν x (Mix.test a h f) := rfl
end Scales

end Manuscript

#print axioms Manuscript.Scales.pulse_eq
#print axioms Manuscript.Scales.tilt_eq
#print axioms Manuscript.Scales.A_zero
#print axioms Manuscript.Scales.unique_peak
#print axioms Manuscript.Scales.test_eq
#print axioms Manuscript.Scales.exponential_eq

