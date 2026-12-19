import checks.JointLimitProof
import checks.StoppedOrderedProof
import checks.PropositionByProjection
import checks.PrefixByMaxima
import checks.PropositionByCompactness
import checks.FourthProof
import checks.GeometricAlternatives
import checks.LayerAlternatives
import checks.AllProofs

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- This route combines ordered limits with compactness, spectral projection, maximal
estimates, conditioning at actual offers, the sampling argument, rank-by-rank counting, and a joint weak limit for both cutoffs. -/
theorem all_by_joint_limit : Results.{u,u'} where
  initialValue := initial_value
  theorem12 := main_by_joint_limit
  lemma21 := lemma21
  proposition22 := proposition22
  proposition23 := proposition23
  lemma24 := lemma24
  lemma25 := lemma25
  lemma26 := lemma26
  proposition27 := proposition27_by_ordered_limits
  lemma28 := lemma28_by_jumps
  lemma29 := lemma29_by_continuation
  lemma210 := lemma210
  lemma211 := lemma211_by_layers
  lemma212 := lemma212_by_ordered_limits
  lemma213 := lemma213
  proposition214 := proposition214
  proposition31 := proposition31_by_compactness
  proposition32 := proposition32_by_projection
  lemma33 := lemma33_by_maxima
  proposition34 := proposition34_by_maxima
  lemma35 := lemma35_by_conditioning
  lemma41 := lemma41_by_stopping
  lemma42 := lemma42_by_stopping
  proposition43 := proposition43_by_stopping
  proposition44 := proposition44_by_joint_limit

end Manuscript

#print axioms Manuscript.all_by_joint_limit

