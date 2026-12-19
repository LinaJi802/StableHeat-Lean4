import checks.BorelConvolution

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

def base (a L : ℝ) := resetTime 1 (pointV a L)
def coeff (a L : ℝ) (t x : ℝ) := a * base a L t x ^ (a-1)

structure Setup (a L : ℝ) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  hL : 0 < L

lemma coeff_eq (ht : 0 ≤ t) (a L x) :
    coeff a L t x = Linear.kill a L (t+1) x := by
  simp only [coeff,base,resetTime,max_eq_left ht,Linear.kill]

namespace Setup
variable (S : Setup a L)
include S

lemma input : Mix.Input a L Mix.zero := ⟨S.ha,S.hL.le,Mix.data_zero⟩

lemma field : SPDE.Field (base a L) := by
  rw [base,← Mix.Y_zero]
  exact S.input.resetY_field zero_lt_one

lemma positive (t x) : 0 < base a L t x := by
  rw [base,← Mix.Y_zero]
  exact S.input.Y_pos S.hL
    (add_pos_of_nonneg_of_pos (le_max_right t 0) zero_lt_one) x

lemma derivative : ∃ U, SpatialDerivative (base a L) U := by
  rw [base,← Mix.Y_zero]
  exact S.input.shift_gradient zero_lt_one

lemma coeff_field : SPDE.Field (coeff a L) := by
  have hh := S.field.power (sub_nonneg.mpr S.ha.1.le) (fun t x => (S.positive t x).le)
  obtain ⟨C,hC,hb⟩ := hh.bound
  refine ⟨measurable_const.mul hh.meas,fun t => continuous_const.mul (hh.space t),
    fun x => continuous_const.mul (hh.time x),|a| * C,by positivity,fun t x => ?_⟩
  rw [coeff,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb t x) (abs_nonneg _)

lemma clip (hf : Data f) : ∃ c, Mix.Linear.Clip (coeff a L) (datum f) c := by
  obtain ⟨c,hc,hb⟩ := S.coeff_field.bound
  refine ⟨c,Free.of_function hf.toBB hf.nn,hc,S.coeff_field.meas,fun t _ x => ?_,
    fun t _ x => ?_⟩
  · exact mul_nonneg (zero_lt_one.trans S.ha.1).le (rpow_nonneg (S.positive t x).le _)
  exact ((le_abs_self _).trans (hb t x)).trans (le_mul_of_one_le_right hc (size_ge t))

end Setup

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.base
#print axioms Manuscript.LinearEstimate.coeff
#print axioms Manuscript.LinearEstimate.Setup
#print axioms Manuscript.LinearEstimate.coeff_eq
#print axioms Manuscript.LinearEstimate.Setup.input
#print axioms Manuscript.LinearEstimate.Setup.field
#print axioms Manuscript.LinearEstimate.Setup.positive
#print axioms Manuscript.LinearEstimate.Setup.derivative
#print axioms Manuscript.LinearEstimate.Setup.coeff_field
#print axioms Manuscript.LinearEstimate.Setup.clip

