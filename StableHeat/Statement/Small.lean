import StableHeat.Statement.Law
import StableHeat.Statement.Variational
import StableHeat.Rectangles.Moment

/-! The lower small-value estimate after Proposition 3.2, in the
notation and time domain of Definition 1.1. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

theorem small_values (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ ≤ T) (D : ℝ) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∃ k > 0, ∃ K > 0, ∃ b₀ > 0,
      ∀ᵐ z ∂spacetime, z.1 ∈ Icc τ T → |z.2| ≤ D → ∀ b ∈ Ioc (0:ℝ) b₀,
      k*b^q a (eigenvalue a) ≤ P.real {w | densityOn u w z ∈ Icc (θ*b) b} ∧
      P.real {w | densityOn u w z ∈ Icc (θ*b) b} ≤
        P.real {w | densityOn u w z ∈ Ioc 0 b} ∧
      P.real {w | densityOn u w z ∈ Ioc 0 b} ≤ K*b^q a (eigenvalue a) := by
  rw [eigenvalue_eq ha]
  obtain ⟨θ,hθ,k,hk,K,hK,b₀,hb₀,hs⟩ :=
    Mix.small_values (((weakEquation_iff ha).mp S).extend.solution ha) ha hμ hτ hT D
  refine ⟨θ,hθ,k,hk,K,hK,b₀,hb₀,?_⟩
  filter_upwards [hs] with z hz ht hx b hb
  obtain ⟨hi,hj⟩ := hz ht hx b hb
  exact ⟨hi,measureReal_mono (fun w hw => ⟨(mul_pos hθ.1 hb.1).trans_le hw.1,hw.2⟩),hj⟩

theorem small_moment (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ ≤ T) (D : ℝ) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∃ k > 0, ∃ K > 0, ∃ h₀ > 0,
      ∀ᵐ z ∂spacetime, z.1 ∈ Icc τ T → |z.2| ≤ D → ∀ h ∈ Ioc (0:ℝ) h₀,
      k*h^eigenvalue a ≤
        (∫ w in {w | densityOn u w z ∈ Icc (θ*h^γ a) (h^γ a)}, densityOn u w z ∂P) ∧
      (∫ w in {w | densityOn u w z ∈ Icc (θ*h^γ a) (h^γ a)}, densityOn u w z ∂P) ≤
        (∫ w in {w | densityOn u w z ∈ Ioc 0 (h^γ a)}, densityOn u w z ∂P) ∧
      (∫ w in {w | densityOn u w z ∈ Ioc 0 (h^γ a)}, densityOn u w z ∂P) ≤ K*h^eigenvalue a := by
  rw [eigenvalue_eq ha]
  exact Mix.small_moment (((weakEquation_iff ha).mp S).extend.solution ha) ha hμ hτ hT D

end StableHeat.Statement
