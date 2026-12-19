import checks.FixedTestProof
import checks.SpectrumByEnergy
import checks.LinearByComparison
import checks.DensityByGap
import checks.AverageByComparison
import checks.JumpByCalculus
import checks.PropositionByCounts
import checks.EveryLargeInteger
import checks.StoppedOrderedProof
import checks.TransferByLimits
import checks.PrefixByMaxima
import checks.GeometricAlternatives
import checks.LayerAlternatives
import checks.AllProofs

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- A combined proof with the fixed-test identities, the pairing argument at
both endpoints, conditional transforms for zero data, compactness with
recorded counts, and separation by a single array of ranked trials. -/
theorem all_by_fixed_tests : Results.{u,u'} where
  initialValue := initial_value
  theorem12 := main_by_fixed_tests
  lemma21 := lemma21
  proposition22 := proposition22_by_approximation
  proposition23 := proposition23_by_energy
  lemma24 := lemma24_by_comparison
  lemma25 := lemma25_by_gap
  lemma26 := lemma26_by_comparison
  proposition27 := proposition27_by_fixed_tests
  lemma28 := lemma28_by_jumps
  lemma29 := lemma29_by_continuation
  lemma210 := lemma210_by_calculus
  lemma211 := lemma211_by_layers
  lemma212 := lemma212_by_ordered_limits
  lemma213 := lemma213_by_fixed_tests
  proposition214 := proposition214_by_pairing
  proposition31 := proposition31_by_counts
  proposition32 := proposition32_by_limits
  lemma33 := lemma33_by_maxima
  proposition34 := proposition34_by_limits
  lemma35 := lemma35_by_conditioning
  lemma41 := lemma41_by_integers
  lemma42 := lemma42_by_stopping
  proposition43 := proposition43_by_stopping
  proposition44 := proposition44_by_joint_limit

end Manuscript

#print axioms Manuscript.all_by_fixed_tests

