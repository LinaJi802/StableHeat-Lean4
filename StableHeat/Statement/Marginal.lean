import StableHeat.Statement.Absorption
import StableHeat.Statement.Weak
import StableHeat.HalfLine.Marginal

/-! Proposition 2.2 stated with ordinary Lebesgue integrals. Any mild
solution with the given Borel initial datum gives the same conditional law.
The probability spaces used for uniqueness in law can differ. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]
variable {f : ℝ → ℝ} {v : ℝ → ℝ → ℝ}

theorem marginal (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    {s t : ℝ≥0} (ht : s ≤ t) (hf : BorelData f)
    (h₀ : v 0 = f) (hv : Absorbs a (diffuse f) v) :
    P[(fun w => exp (-(∫ y, f y ∂(X t w : Measure ℝ)))) | 𝓖 s] =ᵐ[P]
      (fun w => exp (-(∫ y, v ((t:ℝ)-s) y ∂(X s w : Measure ℝ)))) ∧
    P[(fun w => ∫ y, f y ∂(X t w : Measure ℝ)) | 𝓖 s] =ᵐ[P]
      (fun w => ∫ y, diffuse f ((t:ℝ)-s) y ∂(X s w : Measure ℝ)) := by
  have he := (absorption_function ha hf).2.2.2 v h₀ hv ((t:ℝ)-s)
    (sub_nonneg.mpr (show (s:ℝ) ≤ t from ht))
  rw [he,diffuse_eq hf.1]
  exact ((weakEquation_iff ha).mp S).marginal ha ht (borel_iff.mp hf)

theorem same_law {Ω' : Type*} [m' : MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {𝓖' : Filtration ℝ≥0 m'} {N' : Rain a P' 𝓖'}
    {Y : Process Ω'} {w : SpaceDensity Ω'}
    (S : WeakEquation N μ X u) (S' : WeakEquation N' μ Y w) (ha : a ∈ Ioo (1:ℝ) 2) :
    Measurable (fun ω t => X t ω) ∧ Measurable (fun ω t => Y t ω) ∧
    P.map (fun ω t => X t ω) = P'.map (fun ω t => Y t ω) := by
  have H := (weakEquation_iff ha).mp S
  have H' := (weakEquation_iff ha).mp S'
  exact ⟨H.sample_meas,H'.sample_meas,H.same_law H' ha⟩

theorem point_log {x : ℝ} (S : WeakEquation N ⟨Measure.dirac x,inferInstance⟩ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ≥0) (hf : BorelData f)
    (h₀ : v 0 = f) (hv : Absorbs a (diffuse f) v) :
    v t x = - log (∫ w, exp (-(∫ y, f y ∂(X t w : Measure ℝ))) ∂P) := by
  rw [(absorption_function ha hf).2.2.2 v h₀ hv _ t.coe_nonneg]
  exact HalfLine.point_log ha t (x := x) (borel_iff.mp hf) ((weakEquation_iff ha).mp S)

end StableHeat.Statement
