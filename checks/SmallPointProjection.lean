import checks.DensityPointBox
import StableHeat.Statement.Small
import StableHeat.Screen.Grid

noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]


theorem point_two_sided_by_projection (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ ≤ T) (D : ℝ) :
    ∃ k > 0, ∃ K > 0, ∃ b₀ > 0, ∀ᵐ z ∂spacetime,
      z.1 ∈ Icc τ T → |z.2| ≤ D → ∀ b ∈ Ioc (0:ℝ) b₀,
      P.real {w | densityOn u w z ∈ Ioc 0 b} ∈
        Icc (k*b^q a (eigenvalue a)) (K*b^q a (eigenvalue a)) := by
  have H := ((weakEquation_iff ha).mp S).extend.solution ha
  rw [eigenvalue_eq ha]
  obtain ⟨k,hk,K,hK,b,hb,h⟩ := Mix.point_on_box H ha hμ hτ hT D
  refine ⟨k,hk,K,hK,b,hb,?_⟩
  filter_upwards [H.density_point] with z hz ht hx
  exact h hz ht hx

end StableHeat.Statement
#print axioms StableHeat.Statement.point_two_sided_by_projection

