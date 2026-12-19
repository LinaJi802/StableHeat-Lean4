import StableHeat.Statement.PointLaw

noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open ProbabilityTheory SPDE HalfLine
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 : Filtration ℝ≥0 m} {a : ℝ} {μ : State} {N : Rain a P 𝓖}
    {X : Process Ω} {u : SpaceDensity Ω}

/-- All four terms in (2.11) on a single full-measure set, simultaneously
for every nonnegative Laplace parameter and every point-source representative. -/
theorem laplace_chain (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ z ∂spacetime, ∀ L ≥ 0, ∀ V, PointSource a L V →
      let D := ∫ w, exp (-(L*densityOn u w z)) ∂P
      let A := fun h => ∫ w, exp (-(L*average X z.1 h z.2 w)) ∂P
      let B := fun h => exp (-(∫ x, functionV a (fun v => L*kernel h (z.2-v)) z.1 x
        ∂(μ : Measure ℝ)))
      let C := exp (-(∫ x, V z.1 (z.2-x) ∂(μ : Measure ℝ)))
      Tendsto A (𝓝[>] 0) (𝓝 D) ∧ (∀ h > 0, A h = B h) ∧
        Tendsto B (𝓝[>] 0) (𝓝 C) ∧ D = C := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  filter_upwards [heat_laplace_limit S ha,point_laplace S ha,hu.density_point]
    with z h₁ h₂ hz L hL V hv
  have he := h₂ L hL V hv
  have hm := h₁ L hL
  have hs := fun h (hh : 0 < h) => heat_laplace S ha hz.1.le hh z.2 hL
  refine ⟨hm,hs,?_,he⟩
  rw [he] at hm
  exact hm.congr' (eventually_mem_nhdsWithin.mono fun h hh => hs h hh)

end StableHeat.Statement

#print axioms StableHeat.Statement.laplace_chain

