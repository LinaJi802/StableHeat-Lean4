import checks.SignedShiftIdentity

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

/-- Lines 468–470, including signed bounded smooth tests. The two
compensated point-process integrals use exactly the original noise. -/
theorem signed_curve_test (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : SignedCurve T f d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    LocalIntegral N₀ s t (movingSource a u f s t)
      (fun w => movingI (SPDE.path X w) T f d s t) := by
  obtain ⟨B,_,hb⟩ := hc.base.bound
  have h₁ := curve_test hx ha (hc.shift hb) hs hst ht
  have h₂ := smooth_test hx ha hs hst (smooth_constant B)
  have hi := h₁.add h₂.neg
  rw [source_shift] at hi
  exact hi.congr (ae_of_all _ fun w => output_shift hc.base hs hst ht X w d B)

end Details

end Manuscript

#print axioms Manuscript.Details.signed_curve_test

