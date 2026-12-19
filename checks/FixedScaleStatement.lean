import checks.PrintedClause

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open Cutoff
open scoped ContDiff

/-- The same construction, with comparison and convergence in Proposition 3.1,
and the upper bound with Doob's factor and vanishing expected squared error. -/
def Regularizes (a : ℝ) (B : Construction) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}, IsNoise a P 𝓕 N → ∀ μ : State,
    (∀ d > 0, Equation a d P 𝓕 N μ (B.process N μ d) (B.field N μ d) ∧
      (∀ η : State, (μ : Measure ℝ) ≤ η → ∀ᵐ w ∂P, ∀ t,
        (B.process N μ d t w : Measure ℝ) ≤ B.process N η d t w) ∧
      (∀ T, Represents P (B.field N μ d) T) ∧
      Upper a d P 𝓕 N μ (B.process N μ d) (B.field N μ d)) ∧
    (∀ {Ω' : Type u'} [m' : MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
      {𝓖 : Filtration ℝ≥0 m'} {M : Ω' → Measure Mark} {Y : Path Ω'} {v : Density Ω'},
      IsNoise a Q 𝓖 M → Solution a Q 𝓖 M μ Y v →
      ∀ T, Represents Q v T ∧ TendstoInDistribution (Ω := fun _ : ℝ => Ω) (m := fun _ => m)
        (fun d => asL1 (B.field N μ d) T) (𝓝[>] 0) (asL1 v T) (fun _ => P) Q) ∧
    ∀ T ≥ 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ I J : ℝ → Process Ω,
      (∀ d > 0, Pair a d T P 𝓕 N (B.field N μ d) φ (I d) (J d)) →
      Tendsto (fun d => ∫ w, maximum T (I d) (J d) w ∂P) (𝓝[>] 0) (𝓝 0)

/-- Quantifying over spaces and integral versions after selecting the test. -/
def FixedGap (B : Construction) (a d T : ℝ) (μ : State) (φ : ℝ → ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}, IsNoise a P 𝓕 N →
    (∃ I J, Pair a d T P 𝓕 N (B.field N μ d) φ I J ∧
        WeakIdentity P μ (B.process N μ d) φ I) ∧
    ∀ I J, Pair a d T P 𝓕 N (B.field N μ d) φ I J →
      Integrable (maximum T I J) P ∧ 0 < printed a d T μ φ ∧
      (1001/1000) * printed a d T μ φ < (∫ w, maximum T I J w ∂P) ∧
      (∫ w, maximum T I J w ∂P) ≤ 4 * printed a d T μ φ

def FixedTest : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∃ B : Construction, Regularizes.{u,u'} a B ∧
  ∀ μ : State, μ ≠ 0 → ∀ᶠ T in 𝓝[>] (0:ℝ),
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x) ∧ size φ = 1 ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), FixedGap.{u} B a d T μ φ

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.Regularizes
#print axioms Manuscript.Replacement.FixedGap
#print axioms Manuscript.Replacement.FixedTest

