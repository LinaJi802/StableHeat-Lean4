import checks.MovingDriftPrimitive

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}

def signedOutput (X : SPDE.Path Ω) (T : ℝ) (f d : SPDE.Surface) (t : ℝ) (w : Ω) :=
  movingValue T f t (X (max t 0) w) - SPDE.eval (X 0 w) (f 0) -
    driftPrimitive (SPDE.path X w) T d t -
    1/2 * driftPrimitive (SPDE.path X w) T (SPDE.Lap f) t

omit m in
lemma signed_output_eq (X : SPDE.Path Ω) (ht : t ∈ Icc (0:ℝ) T) (w) :
    signedOutput X T f d t w = SPDE.movingI (SPDE.path X w) T f d 0 t := by
  have he : (∫ r in Ioc 0 t, SPDE.eval (SPDE.path X w (min r T)) (d r)) =
      ∫ r in Ioc 0 t, SPDE.eval (SPDE.path X w r) (d r) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    simp only [min_eq_left (hr.2.trans ht.2)]
  rw [signedOutput,movingValue,trim_eq ht,max_eq_left ht.1,driftPrimitive,driftPrimitive,
    trim_eq ht,movingI,change,min_eq_left ht.2,min_eq_left (ht.1.trans ht.2),he]
  rfl

omit m in
lemma signed_output_cadlag (hc : SignedCurve T f d) (hT : 0 ≤ T)
    {w : Ω} (hq : SPDE.Cad (SPDE.path X w)) :
    IsCadlag (fun t => signedOutput X T f d (max t 0) w) := by
  have hi := (((hc.path hT hq).sub (IsCadlag.const (c := SPDE.eval (X 0 w) (f 0)))).sub
    (drift_cont hc.time hT hq).isCadlag).sub
      ((continuous_const (y := (1:ℝ)/2)).mul (drift_cont hc.space hT hq)).isCadlag
  simpa only [signedOutput,movingValue,driftPrimitive,trimTime,max_self,max_assoc,SPDE.path] using! hi

end Details

end Manuscript

#print axioms Manuscript.Details.signed_output_eq
#print axioms Manuscript.Details.signed_output_cadlag

