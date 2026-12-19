import StableHeat.Law.Lone
import StableHeat.Strong.Block

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {U : Ω → ℝ → ℝ}

abbrev Timeline (T : ℝ) := Lp ℝ 1 (Joint.spanTime T)
scoped instance timeMeas (T) : MeasurableSpace (Timeline T) := borel _
scoped instance timeBorel (T) : BorelSpace (Timeline T) := ⟨rfl⟩

open scoped Classical

def timePack (T : ℝ) (u : ℝ → ℝ) : Timeline T :=
  if h : Integrable u (Joint.spanTime T) then h.toL1 u else 0

lemma timePack_coe {u : ℝ → ℝ} (h : Integrable u (Joint.spanTime T)) :
    ⇑(timePack T u) =ᵐ[Joint.spanTime T] u := by
  rw [timePack,dite_eq_left h]; exact h.coeFn_toL1

lemma time_distance (x y : Timeline T) :
    Dist.dist x y = Loeb.delta (Joint.spanTime T) x y := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_sub x y).mono fun z hz => by
    simp only [hz,Pi.sub_apply,norm_eq_abs])

lemma time_integrable_set (T : ℝ) (hm : Measurable (uncurry U)) :
    MeasurableSet {w | Integrable (U w) (Joint.spanTime T)} := by
  have he : {w | Integrable (U w) (Joint.spanTime T)} =
      {w | (∫⁻ z, ‖U w z‖ₑ ∂Joint.spanTime T) < ∞} := by
    ext w
    have hh : Measurable (U w) := hm.comp (measurable_const.prodMk measurable_id')
    exact ⟨fun h => hasFiniteIntegral_iff_eNorm.mp h.2,
      fun h => ⟨hh.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr h⟩⟩
  rw [he]
  exact measurableSet_lt hm.eNorm.lintegral_prod_right' measurable_const

lemma time_dist_meas (hm : Measurable (uncurry U)) (v : Timeline T) :
    Measurable (fun w => Dist.dist (timePack T (U w)) v) := by
  have he : (fun w => Dist.dist (timePack T (U w)) v) = fun w =>
      if Integrable (U w) (Joint.spanTime T) then Loeb.delta (Joint.spanTime T) (U w) v else Dist.dist 0 v := by
    ext w
    split
    next h =>
      rw [time_distance]
      exact integral_congr_ae ((timePack_coe h).mono fun _ hh => by simp only [hh])
    next h => rw [timePack,dite_eq_right h]
  rw [he]
  have hv : Measurable (uncurry fun _ : Ω => ⇑v) := (Lp.stronglyMeasurable v).measurable.comp measurable_snd
  exact Measurable.ite (time_integrable_set T hm) (Loeb.mdelta hm hv) measurable_const

lemma timePack_meas (T) (hm : Measurable (uncurry U)) : Measurable (fun w => timePack T (U w)) := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  exact Joint.via_dist (time_dist_meas hm)


lemma cadlag_mem {u : ℝ → ℝ} (hc : IsCadlag (fun t => u (max t 0))) (T) :
    Integrable u (Joint.spanTime T) := by
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
    (isCompact_Icc (a := (0:ℝ)) (b := T))).exists_norm_le
  refine (IntegrableOn.of_bound (isCompact_Icc.measure_lt_top (μ := volume))
    hc.isRightContinuous.measurable.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => hC _ ⟨x,hx,rfl⟩))).mono_set
      (Ioc_subset_Icc_self (a := (0:ℝ)) (b := T)) |>.congr_fun ?_ measurableSet_Ioc
  exact fun r hr => congrArg u (max_eq_left hr.1.le)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.timePack_meas
#print axioms Manuscript.Mesh.timePack_coe
#print axioms Manuscript.Mesh.cadlag_mem

