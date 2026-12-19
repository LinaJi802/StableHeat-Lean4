import checks.TimeMultiplier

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

structure Perturbed (a L : ℝ) (u : SpaceTime) where
  heat : ClassicalHeat 1 u
  nn : ∀ t ≥ 1, ∀ x, 0 ≤ u t x
  bounded : UpperOnStrips 1 u
  sub : ∀ t > 1, ∀ x, heat.residual t x ≤ -(Linear.kill a L t x * u t x)

structure ErrorControl (a L B r : ℝ) : Prop where
  coefficient : 0 < B
  rate : 0 < r
  bound : ∀ t > 0, ∀ x, W a (x/√t)/t - Linear.kill a L t x ≤ B*t^(-r-1)

namespace Perturbed
variable (U : Perturbed a L u) (e : ErrorControl a L B r)
include U e

lemma le_lift (ht : 1 ≤ t) (x) : u t x ≤ lifted B r u t x :=
  le_mul_of_one_le_left (U.nn _ ht x) (factor_range e.coefficient e.rate ht).1

lemma bounded_lift : UpperOnStrips 1 (lifted B r u) := by
  intro T hT
  obtain ⟨M,hM⟩ := U.bounded T hT
  refine ⟨exp (B/r)*M,fun t ht x => ?_⟩
  exact mul_le_mul (factor_range e.coefficient e.rate ht.1).2 (hM t ht x)
    (U.nn t ht.1 x) (exp_pos _).le

lemma absorption (ht : 1 < t) (x) :
    (multiply B e.rate U.heat).residual t x ≤ -sink a (lifted B r u) t x := by
  have hp := zero_lt_one.trans ht
  have he := mul_le_mul_of_nonneg_right (e.bound t hp x) (U.nn t ht.le x)
  have he' : U.heat.residual t x - B*t^(-r-1)*u t x ≤ -(W a (x/√t)/t * u t x) := by
    linarith only [he,U.sub t ht x]
  rw [multiply_residual]
  refine (mul_le_mul_of_nonneg_left he' (show 0 ≤ factor B r t from (exp_pos _).le)).trans_eq ?_
  unfold sink lifted
  ring

def remove (ha : a ∈ Ioo (1:ℝ) 2) : Killed a 1 (lifted B r u) where
  heat := multiply B e.rate U.heat
  nn t ht x := (U.nn t ht x).trans (U.le_lift e ht x)
  bounded := U.bounded_lift e
  absorb _ ht := U.absorption e ht
  sub t ht x := (U.absorption e ht x).trans (neg_nonpos.mpr
    (mul_nonneg (div_nonneg (Sobolev.potential_pos ha _).le (zero_le_one.trans ht.le))
      ((U.nn t ht.le x).trans (U.le_lift e ht.le x))))

end Perturbed

lemma lifted_width (hw : Width d D u) (B r) :
    Width d (exp (B/r)*D) (lifted B r u) := by
  refine ⟨hw.range,mul_nonneg (exp_pos _).le hw.nonneg,fun x => ?_⟩
  rw [lifted,factor_initial,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.initial x) (exp_pos _).le

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Perturbed
#print axioms Manuscript.LinearEstimate.ErrorControl
#print axioms Manuscript.LinearEstimate.Perturbed.le_lift
#print axioms Manuscript.LinearEstimate.Perturbed.bounded_lift
#print axioms Manuscript.LinearEstimate.Perturbed.absorption
#print axioms Manuscript.LinearEstimate.Perturbed.remove
#print axioms Manuscript.LinearEstimate.lifted_width

