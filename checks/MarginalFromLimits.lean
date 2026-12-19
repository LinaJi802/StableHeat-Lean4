import checks.HalfLineFromLimits
import StableHeat.Statement.Marginal

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE HalfLine Statement
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]
variable {f : ℝ → ℝ} {v : ℝ → ℝ → ℝ}

theorem direct_marginal (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    {s t : ℝ≥0} (ht : s ≤ t) (hf : BorelData f)
    (h₀ : v 0 = f) (hv : Absorbs a (diffuse f) v) :
    P[(fun w => exp (-(∫ y, f y ∂(X t w : Measure ℝ)))) | 𝓖 s] =ᵐ[P]
      (fun w => exp (-(∫ y, v ((t:ℝ)-s) y ∂(X s w : Measure ℝ)))) ∧
    P[(fun w => ∫ y, f y ∂(X t w : Measure ℝ)) | 𝓖 s] =ᵐ[P]
      (fun w => ∫ y, diffuse f ((t:ℝ)-s) y ∂(X s w : Measure ℝ)) := by
  have he := (absorption_function ha hf).2.2.2 v h₀ hv ((t:ℝ)-s)
    (sub_nonneg.mpr (show (s:ℝ) ≤ t from ht))
  rw [he,diffuse_eq hf.1]
  exact via_marginal ((weakEquation_iff ha).mp S) ha ht (borel_iff.mp hf)

theorem direct_same_law {Ω' : Type*} [m' : MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {𝓖' : Filtration ℝ≥0 m'} {N' : Rain a P' 𝓖'}
    {Y : Process Ω'} {w : SpaceDensity Ω'}
    (S : WeakEquation N μ X u) (S' : WeakEquation N' μ Y w) (ha : a ∈ Ioo (1:ℝ) 2) :
    Measurable (fun ω t => X t ω) ∧ Measurable (fun ω t => Y t ω) ∧
    P.map (fun ω t => X t ω) = P'.map (fun ω t => Y t ω) := by
  have H := (weakEquation_iff ha).mp S
  have H' := (weakEquation_iff ha).mp S'
  exact ⟨H.sample_meas,H'.sample_meas,via_same_law H H' ha⟩

end Details

end Manuscript

#print axioms Manuscript.Details.direct_marginal
#print axioms Manuscript.Details.direct_same_law

