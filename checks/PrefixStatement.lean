import checks.Specification

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

def sumThrough {Ω : Type*} (D : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, D (i+1) w

def normBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → ℝ) (C : ℝ) : Prop :=
  Integrable (fun w => D w ^ 2) P ∧ √(∫ w, D w ^ 2 ∂P) ≤ C

/-- Uniform constant, with no independence or centering assumption. -/
def Lemma33 : Prop :=
  ∀ C : ℝ, ∀ δ > 0, ∀ η > 0, ∃ C₀ > 0, C₀ = δ * (1 + 320*C^2/δ^2/η)^2 ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ℕ → Ω → ℝ) (J : ℕ),
    (∀ j ∈ Icc 1 J, normBound P (D j) C) →
    (∀ j ∈ Icc 1 J, normBound P (sumThrough D j) (C*√j)) →
    1 - η ≤ P.real {w | ∀ l ≤ J, ∀ i < l,
      |sumThrough D l w - sumThrough D i w| ≤ δ*l + C₀}

def Proposition44 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, Λ a < 1 → ∀ μ : State, μ ≠ 0 → Separated a μ

end Manuscript

#print axioms Manuscript.Lemma33
#print axioms Manuscript.Proposition44

