import checks.CorrectedStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement

open scoped ContDiff in
/-- The universal estimate on lines 2331–2333, with C as defined on line 2329. -/
def AsPrinted : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ d > 0, ∀ μ : State,
  ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Cutoff.Equation a d P 𝓕 N μ X v →
    ∀ T ≥ 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ I J, Pair a d T P 𝓕 N v φ I J → WeakIdentity P μ X φ I →
      (∫ w, maximum T I J w ∂P) ≤ printed a d T μ φ

end Replacement

/-- All numbered results with corrected estimate and a test of the original sentence. -/
def CheckManuscript : Prop := Verified.{u,u'} ∧ ¬ Replacement.AsPrinted

end Manuscript

#print axioms Manuscript.Replacement.AsPrinted
#print axioms Manuscript.CheckManuscript

