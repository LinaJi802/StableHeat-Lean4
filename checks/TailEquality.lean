import checks.TailGeneration

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}

lemma tail_equality {P Q : Measure (Measure Mark)} [IsFiniteMeasure P]
    (he : ∀ t > 0, P.map (tailMeasure t) = Q.map (tailMeasure t)) :
    P.map (tailMeasure 0) = Q.map (tailMeasure 0) := by
  have hp : P.trim tailEvents_le = Q.trim tailEvents_le := by
    refine Measure.ext_of_generateFrom_of_iUnion tailEvents (fun _ => univ) rfl tailEvents_pi
      (Set.iUnion_const univ) (fun _ => ⟨1,one_pos,univ,MeasurableSet.univ,preimage_univ⟩)
      (fun _ => measure_ne_top _ _) ?_
    intro F hF
    have hm := MeasurableSpace.measurableSet_generateFrom hF
    rw [trim_measurableSet_eq tailEvents_le hm,trim_measurableSet_eq tailEvents_le hm]
    obtain ⟨t,ht,D,hD,rfl⟩ := hF
    rw [← Measure.map_apply (tailMeasure_meas _) hD,← Measure.map_apply (μ := Q)
      (tailMeasure_meas _) hD,he t ht]
  ext B hB
  rw [Measure.map_apply (tailMeasure_meas _) hB,Measure.map_apply (tailMeasure_meas _) hB,
    ← trim_measurableSet_eq tailEvents_le (tail_zero hB),hp,trim_measurableSet_eq tailEvents_le (tail_zero hB)]

lemma base_positive (a) :
    (base a).map (fun w => tailMeasure 0 (N w)) = (base a).map N := by
  apply Measure.map_congr
  filter_upwards [Cloud.support a] with w hw
  exact Measure.restrict_eq_self_of_ae_mem (hw.mono fun _ hp => (later_iff _ _).mpr hp.1)

end Details

end Manuscript

#print axioms Manuscript.Details.tail_equality
#print axioms Manuscript.Details.base_positive

