import checks.ShiftedConvolution
import StableHeat.Weight.Param
import StableHeat.Strong.Layer

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ}
variable {x y h c C : ℝ} {B D : ℝ → ℝ → ℝ} {W U : ℝ × ℝ → ℝ}
  {e z q : ℝ × ℝ} {L : Set (ℝ × ℝ)}

lemma noisyPart_meas (μ) (hu : SPDE.Predictable ℱ u) :
    Measurable (uncurry (noisyPart μ u)) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst)
    ((Joint.mpanel hu).sub (Physical.mM measurable_const measurable_snd.fst measurable_snd.snd))
    measurable_const

def noiseError (μ : SPDE.State) (u : SPDE.Density Ω) (e : ℝ × ℝ)
    (q : (ℝ × ℝ) × Ω) := |translatedDifference (noisyPart μ u q.2) e q.1|

lemma noiseError_meas (μ) (hu : SPDE.Predictable ℱ u) (e) :
    Measurable (noiseError μ u e) := by
  have hm := noisyPart_meas μ hu
  exact continuous_abs.measurable.comp ((hm.comp
    (measurable_snd.prodMk (measurable_fst.add measurable_const))).sub (hm.comp measurable_swap))

end Details

end Manuscript

#print axioms Manuscript.Details.noisyPart_meas
#print axioms Manuscript.Details.noiseError_meas

