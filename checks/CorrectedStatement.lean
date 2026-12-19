import checks.AllStatements
import checks.MaximalClause

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open Cutoff
open scoped ContDiff

variable {Ω : Type*} [m : MeasurableSpace Ω]

def Upper (a d : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (μ : State) (X : Path Ω) (v : Density Ω) : Prop :=
  ∀ T ≥ 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
  (∃ I J, Pair a d T P 𝓕 N v φ I J ∧ WeakIdentity P μ X φ I) ∧
  ∀ I J, Pair a d T P 𝓕 N v φ I J → Integrable (maximum T I J) P ∧
    (∫ w, maximum T I J w ∂P) ≤ 4 * printed a d T μ φ

def Strict (a d : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (μ : State) (X : Path Ω) (v : Density Ω) : Prop :=
  ∃ T ∈ Icc (1:ℝ) 2, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (∀ x, 0 ≤ φ x) ∧ size φ = 1 ∧
    (∃ I J, Pair a d T P 𝓕 N v φ I J ∧ WeakIdentity P μ X φ I) ∧
    ∀ I J, Pair a d T P 𝓕 N v φ I J →
      printed a d T μ φ < ∫ w, maximum T I J w ∂P

/-- The exact mark integral and the maximal inequality have different coefficients. -/
def CorrectedEstimate : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∃ B : Construction,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}, IsNoise a P 𝓕 N → ∀ μ : State,
    (∀ d > 0, Equation a d P 𝓕 N μ (B.process N μ d) (B.field N μ d) ∧
      Upper a d P 𝓕 N μ (B.process N μ d) (B.field N μ d) ∧
      (μ ≠ 0 → Strict a d P 𝓕 N μ (B.process N μ d) (B.field N μ d))) ∧
    ∀ T ≥ 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ I J : ℝ → Process Ω,
      (∀ d > 0, Pair a d T P 𝓕 N (B.field N μ d) φ (I d) (J d)) →
      Tendsto (fun d => ∫ w, maximum T (I d) (J d) w ∂P) (𝓝[>] 0) (𝓝 0)

def Counterexample : Prop :=
  let a := (3:ℝ)/2
  let d := (1:ℝ)/1000
  let μ : State := ⟨Measure.dirac 0,inferInstance⟩
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Ω → Measure Mark)
    (X : Path Ω) (v : Density Ω), IsNoise a P 𝓕 N ∧ Equation a d P 𝓕 N μ X v ∧
      Upper a d P 𝓕 N μ X v ∧ Strict a d P 𝓕 N μ X v

end Replacement

structure Verified : Prop where
  numbered : Results.{u,u'}
  identity : Replacement.IsometryFactor
  estimate : Replacement.CorrectedEstimate.{u}
  counterexample : Replacement.Counterexample

end Manuscript

#print axioms Manuscript.Replacement.Upper
#print axioms Manuscript.Replacement.Strict
#print axioms Manuscript.Replacement.CorrectedEstimate
#print axioms Manuscript.Replacement.Counterexample
#print axioms Manuscript.Verified

