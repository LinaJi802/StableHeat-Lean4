import checks.MixByProjection
import StableHeat.Statement.Mixing

noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]
variable {b h : ℝ} {f : ℝ → ℝ}

theorem projected_mixing (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hb : 0 < b) :
    0 < mixRate a ∧ ∃ c > 0, ∃ C > 0, ∀ᵐ z ∂spacetime,
      z.1 ∈ Icc (1:ℝ) 2 → |z.2| ≤ 1/4 → ∀ ε ∈ Ioc (0:ℝ) 1,
      let Q := tilted P a ε u z
      (∫ w, weight a ε u z w ∂P) ∈
        Icc (c * ε^ρ a (eigenvalue a)) (C * ε^ρ a (eigenvalue a)) ∧
      IsProbabilityMeasure Q ∧
      (∀ h ∈ Icc ε 1, ∀ L ∈ Ioc (0:ℝ) 1, ∀ f, Mix.Gaussian b L f →
        (∫ w, 1 - Z a X z h f w ∂Q) ≤ C*L^(a-1)) ∧
      (∀ h l, ε ≤ h → h ≤ l → l ≤ 1 → ∀ f g, Mix.Gaussian b 1 f → Mix.Gaussian b 1 g →
        |ProbabilityTheory.covariance (Z a X z h f) (Z a X z l g) Q| ≤ C*(h/l)^mixRate a) := by
  rw [mixRate_eq ha,eigenvalue_eq ha,← Gap.omega_eq ha]
  obtain ⟨ho,c,hc,C,hC,he⟩ := Mix.mix_by_projection ha hμ hb (((weakEquation_iff ha).mp S).extend.solution ha)
  refine ⟨ho,c,hc,C,hC,?_⟩
  filter_upwards [he] with z hz ht hx ε hε
  obtain ⟨h₀,hQ,h₁,h₂⟩ := hz ht (hx.trans (by norm_num)) ε hε
  refine ⟨h₀,hQ,h₁,?_⟩
  intro r l hr hl hL f g hf hg
  let Q := tilted P a ε u z
  let _ : IsProbabilityMeasure Q := hQ
  have hh := hε.1.trans_le hr
  have ht' := zero_le_one.trans ht.1
  rw [covariance_eq_sub (Z_memLp S ha hb hh hf z ht' Q) (Z_memLp S ha hb (hh.trans_le hl) hg z ht' Q)]
  exact h₂ _ _ hr hl hL f g hf hg

end StableHeat.Statement

#print axioms StableHeat.Statement.projected_mixing

