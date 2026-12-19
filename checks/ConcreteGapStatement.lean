import checks.FixedScaleStatement
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open Cutoff
open scoped ContDiff

def atom : State := ⟨Measure.dirac (0:ℝ),inferInstance⟩

/-- Smooth, equal to one on [-2,2] and zero outside (-4,4). -/
def profile (x : ℝ) : ℝ :=
  (⟨1,2,by norm_num,by norm_num⟩ : ContDiffBump (0:ℝ)) (x/2)

def ProfileFacts : Prop :=
  ContDiff ℝ ∞ profile ∧ HasCompactSupport profile ∧ size profile = 1 ∧
    (∀ x, profile x ∈ Icc (0:ℝ) 1) ∧ (∀ x, |x| ≤ 2 → profile x = 1) ∧
    (∀ x, 4 ≤ |x| → profile x = 0)

def ExplicitGap : Prop :=
  ProfileFacts ∧ C (3/2) = 2/√π ∧
    ∃ B : Construction, Regularizes.{u,u'} (3/2) B ∧
      ∀ d ∈ Ioc (0:ℝ) (1/100000000),
        FixedGap.{u} B (3/2) d (1/1000000) atom profile

/-- A single probability space, a single noise and the same test at all scales. -/
def SimultaneousFailure : Prop :=
  let a := (3:ℝ)/2
  let T := (1:ℝ)/1000000
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Ω → Measure Mark)
    (B : Construction) (I J : ℝ → Process Ω),
    IsNoise a P 𝓕 N ∧ Regularizes.{0,0} a B ∧
    (∀ d > 0, Pair a d T P 𝓕 N (B.field N atom d) profile (I d) (J d) ∧
      WeakIdentity P atom (B.process N atom d) profile (I d)) ∧
    (∀ d ∈ Ioc (0:ℝ) (1/100000000),
      let E := ∫ w, maximum T (I d) (J d) w ∂P
      let b := (2 / √π) * T * √d
      printed a d T atom profile = b ∧ 0 < b ∧ Integrable (maximum T (I d) (J d)) P ∧
        (1001/1000) * b < E ∧ E ≤ 4*b) ∧
    Tendsto (fun d => ∫ w, maximum T (I d) (J d) w ∂P) (𝓝[>] 0) (𝓝 0)

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.atom
#print axioms Manuscript.Replacement.profile
#print axioms Manuscript.Replacement.ProfileFacts
#print axioms Manuscript.Replacement.ExplicitGap
#print axioms Manuscript.Replacement.SimultaneousFailure

