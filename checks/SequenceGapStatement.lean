import checks.ConcreteGapStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open Cutoff
open scoped ContDiff

/-- A weaker possible reading of the sentence. For fixed data and integrals,
is there even one positive decreasing sequence tending to zero along which
the displayed coefficient works? This formulation requires a construction
already enjoying comparison, joint measurability and convergence in law. -/
def AlongSomeSequence : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ B : Construction, Regularizes.{0,0} a B →
    ∀ μ : State, ∀ T > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}, IsNoise a P 𝓕 N →
    ∀ I J : ℝ → Process Ω,
      (∀ d > 0, Pair a d T P 𝓕 N (B.field N μ d) φ (I d) (J d) ∧
        WeakIdentity P μ (B.process N μ d) φ (I d)) →
    ∃ d : ℕ → ℝ, (∀ i, 0 < d i) ∧ StrictAnti d ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ i, (∫ w, maximum T (I (d i)) (J (d i)) w ∂P) ≤ printed a (d i) T μ φ

/-- The quantifier order fixes the same space, test and two families of
integral versions even before choosing the sequence. -/
def EverySequenceFails : Prop :=
  let a := (3:ℝ)/2
  let T := (1:ℝ)/1000000
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Ω → Measure Mark)
    (B : Construction) (I J : ℝ → Process Ω),
    IsNoise a P 𝓕 N ∧ Regularizes.{0,0} a B ∧
    (∀ d > 0, Pair a d T P 𝓕 N (B.field N atom d) profile (I d) (J d) ∧
      WeakIdentity P atom (B.process N atom d) profile (I d)) ∧
    ∀ d : ℕ → ℝ, (∀ i, 0 < d i) → Tendsto d atTop (𝓝 0) →
      let E := fun i => ∫ w, maximum T (I (d i)) (J (d i)) w ∂P
      let b := fun i => printed a (d i) T atom profile
      Tendsto E atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, 0 < b i ∧ (1001/1000) * b i < E i ∧ E i ≤ 4 * b i

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.AlongSomeSequence
#print axioms Manuscript.Replacement.EverySequenceFails

