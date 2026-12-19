import checks.SignedTestProcess
import StableHeat.WeakLp.Maximal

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

def signedField (a : ℝ) (u : SPDE.Density Ω) (f : SPDE.Surface) : Poisson.Field Ω :=
  fun w p => f p.1 p.2.1 * SPDE.Dynkin.root a (u p.1 w p.2.1) * p.2.2

theorem signed_process (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : SignedCurve T f d) (hT : 0 ≤ T) :
    IntegralOn N₀ (signedField a u f) T (signedOutput X T f d) := by
  refine ⟨hx.cadlag.mono fun _ hw => signed_output_cadlag hc hT hw,fun t ht => ?_⟩
  have hh := signed_curve_test hx ha hc le_rfl ht.1 ht.2
  exact (hh.congr (ae_of_all _ fun w => (signed_output_eq X ht w).symm)).prob ht.1

end Details

end Manuscript

#print axioms Manuscript.Details.signedField
#print axioms Manuscript.Details.signed_process

