import checks.HeatAfterStopping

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

variable {A : Set Ω} {D : Set (Measure StableHeat.Mark)} {Z : World → ℝ}


lemma early_adapted (a s) : Measurable[flow a s] (early s ∘ Cloud.N) := by
  apply past_map
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [early,comp_apply,Measure.restrict_apply hB]
    exact mN_eval (hB.inter (measurable_fst measurableSet_Ioc))
  intro w p hp
  ext B hB
  have hh : MeasurableSet {p : StableHeat.Mark | p.1 ∈ Ioc (0:ℝ) s} :=
    measurable_fst measurableSet_Ioc
  simp only [early,comp_apply,Measure.restrict_apply hB,mark,add_N,add_apply]
  rw [Measure.dirac_apply' _ (hB.inter hh),
    indicator_of_notMem (show p ∉ B ∩ {p : StableHeat.Mark | p.1 ∈ Ioc (0:ℝ) s} from
      fun h => hp.not_ge h.2.2),add_zero]

lemma rain_factor (R : Rain a P ℱ) (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s] A) :
    MeasurePreserving (fun w => ((early s ∘ R.N) w,(Counting.later s ∘ R.N) w))
      (P.restrict A)
      (((P.restrict A).map (early s ∘ R.N)).prod (P.map (Counting.later s ∘ R.N))) := by
  have hx := R.early_meas hs
  have hx' := hx.mono (ℱ.le s) le_rfl
  have hy := (Counting.later_meas s).comp R.measurable
  refine ⟨hx'.prodMk hy,(Measure.prod_eq ?_).symm⟩
  intro U V hU hV
  rw [Measure.map_apply (hx'.prodMk hy) (hU.prod hV),Measure.map_apply hx' hU,
    Measure.map_apply hy hV,Measure.restrict_apply (hx' hU),
    Measure.restrict_apply ((hx'.prodMk hy) (hU.prod hV))]
  have hi := R.future s hs
  rw [Indep_iff] at hi
  refine Eq.trans (congrArg P ?_)
    (hi _ _ ((hx hU).inter hA) (MeasurableSpace.measurableSet_comap.mpr ⟨V,hV,rfl⟩))
  ext w
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end Details

end Manuscript

#print axioms Manuscript.Details.early_adapted
#print axioms Manuscript.Details.rain_factor

