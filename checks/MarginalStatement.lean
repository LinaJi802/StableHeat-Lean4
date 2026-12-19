import checks.ComparisonStatement
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- Proposition 2.2. Neither the noise space nor the filtration of the
second solution need coincide with those of the first one. -/
def Proposition22 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ μ : State,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X v →
    (∀ s t : ℝ≥0, s ≤ t → ∀ f, Datum f → ∀ V : Field,
      V 0 = f → Mild a (heatFunction f) V →
      P[(fun w => exp (-(∫ y, f y ∂(X t w : Measure ℝ)))) | 𝓕 s] =ᵐ[P]
        (fun w => exp (-(∫ y, V ((t:ℝ)-s) y ∂(X s w : Measure ℝ)))) ∧
      P[(fun w => ∫ y, f y ∂(X t w : Measure ℝ)) | 𝓕 s] =ᵐ[P]
        (fun w => ∫ y, heatFunction f ((t:ℝ)-s) y ∂(X s w : Measure ℝ))) ∧
    ∀ {Ω' : Type u'} [m' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {𝓕' : Filtration ℝ≥0 m'} {N' : Ω' → Measure Mark} {Y : Path Ω'} {v' : Density Ω'},
      IsNoise a P' 𝓕' N' → Solution a P' 𝓕' N' μ Y v' →
      Measurable (fun w t => X t w) ∧ Measurable (fun w t => Y t w) ∧
        P.map (fun w t => X t w) = P'.map (fun w t => Y t w)

end Manuscript

#print axioms Manuscript.Proposition22

