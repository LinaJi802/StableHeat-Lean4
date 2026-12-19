import checks.AllFixedTests
import checks.UniformCheck

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- All 25 numbered environments and the corrected unnumbered estimate. -/
theorem verified_by_fixed_tests : Verified.{u,u'} :=
  ⟨all_by_fixed_tests,Replacement.identity,Replacement.corrected,Replacement.counterexample⟩

/-- The original sentence is false even when the parameters, test and
observation time are fixed before choosing a positive cutoff sequence. -/
theorem full_check : UniformCheck.{u,u'} :=
  ⟨⟨verified_by_fixed_tests,refutation⟩,Replacement.fixed_test,Replacement.explicit_gap,
    Replacement.simultaneous_failure,Replacement.every_sequence_fails,Replacement.no_sequence⟩

end Manuscript

#print axioms Manuscript.verified_by_fixed_tests
#print axioms Manuscript.full_check

