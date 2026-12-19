import checks.AllStatements
import checks.SecondProof
import checks.ThirdProof
import checks.OrderedAlternative
import checks.EnvelopeAlternative
import checks.Contract
import checks.ComparisonProof
import checks.MarginalProof
import checks.SpectralProof
import checks.LinearProof
import checks.UniformDensity
import checks.UniformAverage
import checks.GeometricProof
import checks.BothProof
import checks.JumpProof
import checks.LowProof
import checks.HeatIdentityProof
import checks.CutLawProof
import checks.MixingProof
import checks.PrefixProof
import checks.ScreeningProof
import checks.PackingProof
import checks.OrderedProof
import checks.EnvelopeProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

theorem initial_value : InitialValue.{u} := by
  intro a ha μ Ω m P hP 𝓕 N X v hn hs
  exact initial hn ha hs

theorem proposition44_area : Proposition44 := by
  intro a ha hl μ hμ
  obtain ⟨Ω,m,P,hP,𝓕,R,X,Y,v,w,hx,hy,_,hg,_⟩ :=
    StableHeat.Cut.Concentration.separation ha hl hμ
  exact ⟨Ω,m,P,hP,𝓕,R.N,X,Y,v,w,noise R,(solution_iff R ha).mpr hx,
    (solution_iff R ha).mpr hy,hg⟩

theorem proposition44_sampling : Proposition44 := by
  intro a ha hl μ hμ
  obtain ⟨Ω,m,P,hP,𝓕,R,X,Y,v,w,hx,hy,_,hg,_⟩ :=
    StableHeat.Cut.Concentration.separation_by_sampling ha hl hμ
  exact ⟨Ω,m,P,hP,𝓕,R.N,X,Y,v,w,noise R,(solution_iff R ha).mpr hx,
    (solution_iff R ha).mpr hy,hg⟩

/-- The common parts of the three proofs. Each of the five arguments
below is supplied by its designated route. -/
theorem assemble (t : Theorem12.{u}) (h : Lemma41.{u}) (k : Lemma42.{u})
    (g : Proposition43.{u}) (s : Proposition44) : Results.{u,u'} where
  initialValue := initial_value
  theorem12 := t
  lemma21 := lemma21
  proposition22 := proposition22
  proposition23 := proposition23
  lemma24 := lemma24
  lemma25 := lemma25
  lemma26 := lemma26
  proposition27 := proposition27
  lemma28 := lemma28
  lemma29 := lemma29
  lemma210 := lemma210
  lemma211 := lemma211
  lemma212 := lemma212
  lemma213 := lemma213
  proposition214 := proposition214
  proposition31 := proposition31
  proposition32 := proposition32
  lemma33 := lemma33
  proposition34 := proposition34
  lemma35 := lemma35
  lemma41 := h
  lemma42 := k
  proposition43 := g
  proposition44 := s

/-- Exponential tests and the first argument for separation. -/
theorem all_by_tests : Results.{u,u'} :=
  assemble main lemma41_alternate lemma42_alternate proposition43_alternate proposition44

/-- Exponential tests and the integral argument for separation. -/
theorem all_by_area : Results.{u,u'} :=
  assemble StableHeat.Cut.Concentration.main_by_area lemma41_alternate lemma42_alternate
    proposition43_alternate proposition44_area

/-- The five-stage sampling proof and the integral argument for separation. -/
theorem all_by_sampling : Results.{u,u'} :=
  assemble StableHeat.Restart.main_by_sampling lemma41 lemma42 proposition43 proposition44_sampling

/-- A single entry point for all numbered results. -/
theorem all_results : Results.{u,u'} := all_by_sampling

end Manuscript

#print axioms Manuscript.initial_value
#print axioms Manuscript.proposition44_area
#print axioms Manuscript.proposition44_sampling
#print axioms Manuscript.assemble
#print axioms Manuscript.all_by_tests
#print axioms Manuscript.all_by_area
#print axioms Manuscript.all_by_sampling
#print axioms Manuscript.all_results

