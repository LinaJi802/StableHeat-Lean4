import StableHeat.Statement.Small
import StableHeat.Screen.Grid

noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]


theorem point_two_sided (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ ≤ T) (D : ℝ) :
    ∃ k > 0, ∃ K > 0, ∃ b₀ > 0, ∀ᵐ z ∂spacetime,
      z.1 ∈ Icc τ T → |z.2| ≤ D → ∀ b ∈ Ioc (0:ℝ) b₀,
      P.real {w | densityOn u w z ∈ Ioc 0 b} ∈
        Icc (k*b^q a (eigenvalue a)) (K*b^q a (eigenvalue a)) := by
  obtain ⟨_,_,k,hk,K,hK,b₀,hb₀,hh⟩ := small_values S ha hμ hτ hT D
  refine ⟨k,hk,K,hK,b₀,hb₀,?_⟩
  filter_upwards [hh] with z hz ht hx b hb
  obtain ⟨h₁,h₂,h₃⟩ := hz ht hx b hb
  exact ⟨h₁.trans h₂,h₃⟩

lemma dyadic_grid (J j : ℕ) (hj : j ≤ J) :
    Mix.grid j = (2:ℝ)^(-(j:ℤ)) ∧ Mix.grid J ≤ Mix.grid j ∧ Mix.grid j ≤ 1 := by
  refine ⟨?_,Mix.grid_anti hj,Mix.grid_le j⟩
  rw [Mix.grid,zpow_neg,zpow_natCast,one_div,inv_pow]

end StableHeat.Statement

#print axioms StableHeat.Statement.point_two_sided
#print axioms StableHeat.Statement.dyadic_grid

