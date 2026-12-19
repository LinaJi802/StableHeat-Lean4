import checks.UniformCheckStatement
import checks.ManuscriptCheck
import checks.SequenceGapProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

theorem uniform_check : UniformCheck.{u,u'} :=
  ⟨check_manuscript,Replacement.fixed_test,Replacement.explicit_gap,
    Replacement.simultaneous_failure,Replacement.every_sequence_fails,Replacement.no_sequence⟩

end Manuscript

#print axioms Manuscript.uniform_check

