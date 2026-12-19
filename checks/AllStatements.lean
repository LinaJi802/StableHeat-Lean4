import checks.Specification
import checks.ComparisonStatement
import checks.MarginalStatement
import checks.SpectralStatement
import checks.LinearStatement
import checks.DensityStatement
import checks.GeometricStatement
import checks.BothStatement
import checks.JumpStatements
import checks.HeatIdentityStatement
import checks.CutLawStatement
import checks.MixingStatement
import checks.PrefixStatement
import checks.ScreeningStatement
import checks.PackingStatement
import checks.OrderedStatement
import checks.EnvelopeStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- Definition 1.1 is Solution in Specification.lean. Its initial
condition is a consequence, proved without adding it as a hypothesis. -/
def InitialValue : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ μ : State,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X v → ∀ᵐ w ∂P, X 0 w = μ

/-- The 24 numbered claims, together with the initial-value consequence
of Definition 1.1. This module and the entire statement tree have no
dependency on StableHeat or on the files proving these propositions.
The universe parameters for different noise spaces are independent. -/
structure Results : Prop where
  initialValue : InitialValue.{u}
  theorem12 : Theorem12.{u}
  lemma21 : Lemma21
  proposition22 : Proposition22.{u,u'}
  proposition23 : Proposition23
  lemma24 : Lemma24
  lemma25 : Lemma25.{u}
  lemma26 : Lemma26.{u}
  proposition27 : Proposition27.{u}
  lemma28 : Lemma28.{u}
  lemma29 : Lemma29.{u}
  lemma210 : Lemma210.{u}
  lemma211 : Lemma211.{u}
  lemma212 : Lemma212.{u}
  lemma213 : Lemma213.{u}
  proposition214 : Proposition214
  proposition31 : Proposition31.{u,u'}
  proposition32 : Proposition32.{u}
  lemma33 : Lemma33.{u}
  proposition34 : Proposition34.{u}
  lemma35 : Lemma35.{u}
  lemma41 : Lemma41.{u}
  lemma42 : Lemma42.{u}
  proposition43 : Proposition43.{u}
  proposition44 : Proposition44

end Manuscript

#print axioms Manuscript.InitialValue
#print axioms Manuscript.Results

