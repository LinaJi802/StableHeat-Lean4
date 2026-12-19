import StableHeat.Statement.Screen
import StableHeat.Statement.Small
import StableHeat.Screen

/-! Proposition 3.4. The prefix sum starts at j=1 and includes j=k.
The constants and the null set are uniform in the depth J. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

theorem screening (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ c > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ C₀ > 0,
    ∀ᵐ z ∂spacetime, z.1 ∈ Icc (1:ℝ) 2 → |z.2| ≤ 1/4 → ∀ J : ℕ,
      let ε := (1/2:ℝ)^J
      c * ε^ρ a (eigenvalue a) ≤ P.real
        {w | ε^(-γ a)*densityOn u w z ∈ Icc c₁ c₂ ∧
          (∫ _ : ℝ, (1:ℝ) ∂(X z.1.toNNReal w : Measure ℝ)) ≤ c₃ ∧
          ∀ k ∈ Icc 1 J, screenSum a L z.2 (X z.1.toNNReal w) k ≤ η*k+C₀} := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  rw [eigenvalue_eq ha]
  filter_upwards [Mix.screen ha hμ hu hη] with L hL
  obtain ⟨c,hc,B,hs⟩ := hL
  refine ⟨c,hc,B.c₁,B.p₁,B.c₂,B.p₂,B.c₃,B.p₃,B.C₀,B.p₀,?_⟩
  filter_upwards [hs] with z hz ht hx J
  refine (hz ht (hx.trans (by norm_num)) J).trans (measureReal_mono ?_)
  intro w hw
  refine ⟨hw.1,(eval_one (X z.1.toNNReal w)).trans_le hw.2.1,fun k hk => ?_⟩
  rw [← ledger_eq]
  exact hw.2.2 k hk.2

end StableHeat.Statement
