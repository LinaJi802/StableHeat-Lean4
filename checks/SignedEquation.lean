import checks.FullMovingIntegral
import checks.WholeClosedInterval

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

/-- One event for every real time on the interval, with an arbitrary
càdlàg version of the compensated integral for the signed test. -/
theorem signed_equation (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : SignedCurve T f d) (hT : 0 ≤ T) {I : ℝ → Ω → ℝ}
    (hi : IntegralOn N₀ (signedField a u f) T I) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) T,
      SPDE.eval (X t w) (f t) = SPDE.eval μ (f 0) +
        (∫ r in Ioc 0 t, SPDE.eval (X r w) (d r)) +
        1/2 * (∫ r in Ioc 0 t, SPDE.eval (X r w) (lap (f r))) + I t w := by
  filter_upwards [hx.initial,integral_on_unique hi (signed_process hx ha hc hT) hT]
    with w h₀ hw
  intro t ht
  rw [hw t ht,signedOutput,movingValue,trim_eq ht,max_eq_left ht.1,h₀,
    driftPrimitive,driftPrimitive,trim_eq ht]
  simp only [SPDE.Lap,SPDE.path]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.signed_equation

