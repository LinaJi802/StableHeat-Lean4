import checks.InteriorHeatKernel

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)
open StableHeat.SPDE (Field)

theorem continuous_J (hu : Controlled u) : Continuous (uncurry (J u)) := by
  have he : uncurry (J u) = fun z => ∫ r, truncated u z r := by
    ext z
    rw [truncated,integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro z
  let T := max z.1 0 + 1
  have hT := add_pos_of_nonneg_of_pos (le_max_right z.1 0) zero_lt_one
  have ht : z.1 < T := lt_add_of_le_of_pos (le_max_left ..) zero_lt_one
  obtain ⟨B,hB,hb⟩ := hu.bound T hT
  refine continuousAt_of_dominated (F := truncated u)
    (bound := (Ioc (0:ℝ) T).indicator (fun _ => B))
    (.of_forall fun w => ((back_meas hu.meas w.1 w.2).indicator
      measurableSet_Ioc).aestronglyMeasurable) ?_
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)) ?_
  · filter_upwards [continuousAt_fst.eventually (gt_mem_nhds ht)] with w hw
    refine ae_of_all _ fun r => ?_
    unfold truncated
    by_cases hr : r ∈ Ioc 0 w.1
    · rw [indicator_of_mem hr,indicator_of_mem (Ioc_subset_Ioc_right hw.le hr),
        Real.norm_eq_abs]
      exact P_bound (hb _ (hr.2.trans hw.le)) _ _
    rw [indicator_of_notMem hr,norm_zero]
    exact indicator_nonneg (fun _ _ => hB) _
  exact (Measure.ae_ne volume z.1).mono fun _ hs => truncated_cont hu _ hs

lemma continuous_solution (hf : Data f) (hc : Continuous f) (hk : Controlled k)
    (he : ∀ t, u t = fun x => P t f x - J k t x) :
    Continuous (uncurry u) := by
  have h : Continuous (uncurry (datum f)) := by
    simpa only [uncurry,datum,sub_zero] using! P_continuous hf.toBB hc 0
  refine (h.sub (continuous_J hk)).congr ?_
  exact fun z => (congrFun (he z.1) z.2).symm

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.continuous_J
#print axioms Manuscript.LinearEstimate.continuous_solution

