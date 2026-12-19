import checks.FourthProof
import checks.GeometricAlternatives
import checks.LayerAlternatives
import checks.AllProofs

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- Four components of this route use compensator identities, spatial layer integration,
the exponential integrating factor and the five-stage sampling construction. -/
theorem all_by_ordered_limits : Results.{u,u'} where
  initialValue := initial_value
  theorem12 := main_by_ordered_limits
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
  proposition31 := proposition31
  proposition32 := proposition32
  lemma33 := lemma33
  proposition34 := proposition34
  lemma35 := lemma35
  lemma41 := lemma41
  lemma42 := lemma42
  proposition43 := proposition43
  proposition44 := proposition44_sampling

end Manuscript

#print axioms Manuscript.all_by_ordered_limits

