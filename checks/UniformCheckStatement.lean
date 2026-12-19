import checks.SequenceGapStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- Numbered results and correction, including the fixed-test check of the
unnumbered assertion after the isometry on page 26. -/
structure UniformCheck : Prop where
  manuscript : CheckManuscript.{u,u'}
  all_initial_data : Replacement.FixedTest.{u,u'}
  concrete : Replacement.ExplicitGap.{u,u'}
  same_noise : Replacement.SimultaneousFailure
  any_sequence : Replacement.EverySequenceFails
  negative : ¬ Replacement.AlongSomeSequence

end Manuscript

#print axioms Manuscript.UniformCheck

