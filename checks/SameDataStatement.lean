import checks.UniformCheckStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open scoped ContDiff

/-- Vary just the proposed multiplicative coefficient. At universe zero,
K = 1 gives exactly the quantifiers of AsPrinted. -/
def ValidFactor (K : ℝ) : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ d > 0, ∀ μ : State,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Cutoff.Equation a d P 𝓕 N μ X v →
    ∀ T ≥ 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ I J, Pair a d T P 𝓕 N v φ I J → WeakIdentity P μ X φ I →
      (∫ w, maximum T I J w ∂P) ≤ K * printed a d T μ φ

/-- The implication from the weak cutoff equation alone also supplies both
integral versions. No construction, common coupling or comparison is assumed. -/
def EveryEquation : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ d > 0, ∀ μ : State,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Cutoff.Equation a d P 𝓕 N μ X v → Upper a d P 𝓕 N μ X v

/-- At each cutoff the noise, equation, filtration and even the sample
space can change. Only the initial measure and test are held fixed. -/
def VaryingSpaces : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ μ : State, ∀ T ≥ 0, ∀ φ : ℝ → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
  ∀ d : ℕ → ℝ, (∀ i, 0 < d i) → Tendsto d atTop (𝓝 0) →
  ∀ (Ω : ℕ → Type u) [m : ∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (𝓕 : ∀ i, Filtration ℝ≥0 (m i)) (N : ∀ i, Ω i → Measure Mark)
    (X : ∀ i, Path (Ω i)) (v : ∀ i, Density (Ω i)) (I J : ∀ i, Process (Ω i)),
    (∀ i, IsNoise a (P i) (𝓕 i) (N i)) →
    (∀ i, Cutoff.Equation a (d i) (P i) (𝓕 i) (N i) μ (X i) (v i)) →
    (∀ i, Pair a (d i) T (P i) (𝓕 i) (N i) (v i) φ (I i) (J i)) →
    let E := fun i => ∫ w, maximum T (I i) (J i) w ∂P i
    (∀ i, Integrable (maximum T (I i) (J i)) (P i) ∧ E i ≤ 4 * printed a (d i) T μ φ) ∧
      Tendsto E atTop (𝓝 0)

def NecessaryFactor : Prop := ∀ K : ℝ, ValidFactor.{0} K → (1001:ℝ)/1000 < K

end Replacement

structure Checked : Prop where
  fixed : UniformCheck.{u,u'}
  printed : Replacement.ValidFactor.{0} 1 ↔ Replacement.AsPrinted
  invalid : ¬ Replacement.ValidFactor.{0} 1
  corrected : Replacement.ValidFactor.{u} 4
  necessary : Replacement.NecessaryFactor
  universal : Replacement.EveryEquation.{u}
  sequence : Replacement.VaryingSpaces.{u}

end Manuscript

#print axioms Manuscript.Replacement.ValidFactor
#print axioms Manuscript.Replacement.EveryEquation
#print axioms Manuscript.Replacement.VaryingSpaces
#print axioms Manuscript.Replacement.NecessaryFactor
#print axioms Manuscript.Checked

