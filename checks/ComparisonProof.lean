import checks.ComparisonStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat


theorem lemma21 : Lemma21 := by
  intro a ha
  refine ⟨Heat.measureV a,Heat.functionV a,?_,?_,?_,?_,?_⟩
  · intro μ h
    exact Statement.absorption_measure ha μ
  · intro f hf
    exact Statement.absorption_function ha hf
  · intro μ h s hs t ht
    exact Statement.semigroup ha μ hs ht
  · intro μ ν h k t ht x
    exact Statement.subadditive ha μ ν ht x
  · intro f g hf hg t ht x
    exact Statement.comparison ha hf hg ht x

end Manuscript

#print axioms Manuscript.lemma21

