import checks.MassPeak
import checks.PeakIncludesPoint

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint Cloud
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} [IsProbabilityMeasure P]


omit [IsProbabilityMeasure P] in
lemma raw_peak_meas {I : ℝ → Ω → ℝ}
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => I (max t 0) w)) (hT : 0 ≤ T)
    (hm : ∀ t ∈ Icc 0 T, Measurable (I t)) : AEMeasurable (peak I T) P := by
  apply NullMeasurable.aemeasurable
  change Measurable (fun w : Aug P => peak I T (forget P w))
  apply measurable_of_Ioi
  intro v
  have hg : MeasurableSet (crossing (clockGrid T) I v) := by
    apply @Cross.mhit Ω m _ _ _ (grid_count T) _ (fun _ => MeasurableSet.univ)
    intro t ht
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hm t (grid_times hT ht)))
  exact hg.nullMeasurableSet.congr (peak_event hc hT v).symm

end Details

end Manuscript

#print axioms Manuscript.Details.raw_peak_meas

