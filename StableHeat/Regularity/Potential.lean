import StableHeat.Regularity.HeatGradient

/-! Differentiate the heat potential of a Borel source which is uniformly
bounded up to each finite time. Only time continuity is used to establish
time continuity of the result. This leaves room for Borel initial data. -/
noncomputable section
namespace StableHeat.Smoothing
open Real Set Filter MeasureTheory Topology Heat
open Form (m)
variable {a b T s t r x C B : ℝ} {f g : ℝ → ℝ} {u F G : SpaceTime}


def gradJ (F : SpaceTime) (t x : ℝ) :=
  ∫ r in Ioc 0 t, gradient r (F (t-r)) x

lemma lag (F : SpaceTime) (t x) :
    J F t x = ∫ r in Ioc 0 t, P r (F (t-r)) x := by
  rcases le_total t 0 with ht|ht
  · simp [J,Ioc_eq_empty_of_le ht]
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (back F t x) t
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht] at he
  simpa only [J,back,sub_sub_cancel] using he.symm

structure Controlled (F : SpaceTime) : Prop where
  meas : Measurable (Function.uncurry F)
  bound : ∀ T > 0, ∃ B ≥ 0, ∀ s ≤ T, ∀ z, |F s z| ≤ B

lemma control (hF : SPDE.Field F) : Controlled F := by
  obtain ⟨B,hB,hb⟩ := hF.bound
  exact ⟨hF.meas,fun _ _ => ⟨B,hB,fun r _ => hb r⟩⟩

lemma gradient_time (hf : BB f) (hc : Continuous f) (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun s => gradient s f x) t := by
  obtain ⟨B,hB⟩ := hf.bound
  have hii : ContinuousAt (fun r : ℝ => (√r)⁻¹) t := continuous_sqrt.continuousAt.inv₀ (sqrt_pos_of_pos ht).ne'
  refine hii.mul ?_
  refine continuousAt_of_dominated (μ := m) (F := fun s y => y * f (x + √s*y))
    (.of_forall fun s => by fun_prop) (.of_forall fun s => ae_of_all _ fun y => ?_)
    (gaussian_id.abs.mul_const B) (ae_of_all _ fun _ => by fun_prop)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

namespace Controlled
variable (hF : Controlled F)
include hF

lemma bb (s) : BB (F s) := by
  obtain ⟨B,_,hb⟩ := hF.bound (max s 1) (lt_of_lt_of_le zero_lt_one (le_max_right ..))
  exact ⟨slice hF.meas s,B,hb _ (le_max_left ..)⟩

lemma gradient_lag (t x) : Measurable (fun r => gradient r (F (t-r)) x) :=
  gradient_meas (W := fun r => F (t-r)) measurable_id' measurable_const
    (hF.meas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))

lemma J_gradient (t x) : HasDerivAt (J F t) (gradJ F t x) x := by
  rcases le_or_gt t 0 with ht|ht
  · rw [show J F t = fun _ => 0 by ext; simp [J,Ioc_eq_empty_of_le ht]]
    simpa only [gradJ,Ioc_eq_empty_of_le ht,Measure.restrict_empty,integral_zero_measure]
      using! hasDerivAt_const x (0:ℝ)
  obtain ⟨B,_,hb⟩ := hF.bound t ht
  have he : J F t = fun z => ∫ r in Ioc 0 t, P r (F (t-r)) z := funext (lag F t)
  have hm (z) : Measurable (fun r => P r (F (t-r)) z) :=
    param_P (F := fun r => F (t-r)) measurable_id' measurable_const
      (hF.meas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  rw [he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 t))
    (F := fun z r => P r (F (t-r)) z) (F' := fun z r => gradient r (F (t-r)) z)
    univ_mem (.of_forall fun z => (hm z).aestronglyMeasurable) ?_
    (hF.gradient_lag t x).aestronglyMeasurable ?_ (weight_int B ht.le) ?_).2
  · refine Integrable.of_bound (hm x).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]
    exact P_bound (hb _ (sub_le_self _ hr.1.le)) _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    intro z _
    rw [Real.norm_eq_abs]
    exact gradient_bound (hb _ (sub_le_self _ hr.1.le)) _ _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact fun z _ => (heat_gradient (hF.bb _) hr.1).1 z

lemma gradJ_bound (hT : 0 < T) :
    ∃ C ≥ 0, ∀ s ≤ T, ∀ z, |gradJ F s z| ≤ C := by
  obtain ⟨B,hB,hb⟩ := hF.bound T hT
  have hi := weight_int B hT.le
  have hn := ae_of_all (volume.restrict (Ioc 0 T)) (weight_nonneg hB)
  refine ⟨∫ r in Ioc 0 T, weightBound B r,integral_nonneg_of_ae hn,?_⟩
  intro s hs z
  have he : Ioc 0 s ⊆ Ioc 0 T := Ioc_subset_Ioc_right hs
  refine le_trans ?_ (setIntegral_mono_set hi hn (Eventually.of_forall he))
  rw [gradJ,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mono_set he) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]
  exact gradient_bound (hb _ ((sub_le_self _ hr.1.le).trans hs)) _ _

lemma gradJ_meas : Measurable (Function.uncurry (gradJ F)) := by
  have he : Function.uncurry (gradJ F) = fun z : ℝ × ℝ =>
      ∫ r, if r ∈ Ioc 0 z.1 then gradient r (F (z.1-r)) z.2 else 0 := by
    ext z
    rw [Function.uncurry,gradJ,← integral_indicator measurableSet_Ioc]
    simp only [Set.indicator]
  rw [he]
  refine param_integral (h := fun (z : ℝ × ℝ) r =>
    if r ∈ Ioc 0 z.1 then gradient r (F (z.1-r)) z.2 else 0) ?_
  refine Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))) ?_ measurable_const
  exact gradient_meas (W := fun z : (ℝ × ℝ) × ℝ => F (z.1.1-z.2)) measurable_snd
    (measurable_snd.comp measurable_fst) (hF.meas.comp
      (show Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ => (z.1.1.1-z.1.2,z.2)) by fun_prop))

lemma grad_control : Controlled (gradJ F) := ⟨hF.gradJ_meas,fun _ => hF.gradJ_bound⟩

lemma grad_space (t : ℝ) : Continuous (gradJ F t) := by
  rcases le_or_gt t 0 with ht|ht
  · have he : gradJ F t = fun _ => 0 := by ext; simp [gradJ,Ioc_eq_empty_of_le ht]
    rw [he];exact continuous_const
  obtain ⟨B,_,hb⟩ := hF.bound t ht
  refine continuous_of_dominated (μ := volume.restrict (Ioc 0 t))
    (F := fun z r => gradient r (F (t-r)) z)
    (fun z => (hF.gradient_lag _ _).aestronglyMeasurable) ?_ (weight_int B ht.le) ?_
  · intro z
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]
    exact gradient_bound (hb _ (sub_le_self _ hr.1.le)) _ _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (heat_gradient (hF.bb _) hr.1).2

lemma grad_follow (hG : Controlled G) (hd : ∀ r z, HasDerivAt (F r) (G r z) z) :
    gradJ F = J G := by
  ext t x
  rw [gradJ,lag]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [gradient_follow (hF.bb _) (hG.bb _) (hd _) hr.1]

lemma fixed_gradient (hc : ∀ y, Continuous (fun s => F s y)) (r t x) :
    ContinuousAt (fun s => gradient r (F (s-r)) x) t := by
  obtain ⟨T,h⟩ := exists_gt (max (t-r) 0)
  obtain ⟨ht,hT⟩ := max_lt_iff.mp h
  obtain ⟨B,_,hb⟩ := hF.bound T hT
  refine continuousAt_const.mul ?_
  refine continuousAt_of_dominated (μ := m) (F := fun s y => y * F (s-r) (x + √r*y))
    (.of_forall fun s => (measurable_id'.mul ((hF.bb (s-r)).meas.comp
      (show Measurable (fun y : ℝ => x + √r*y) by fun_prop))).aestronglyMeasurable)
      ?_ (gaussian_id.abs.mul_const B) ?_
  · filter_upwards [(show ContinuousAt (fun s => s-r) t from by fun_prop).eventually
      (ge_mem_nhds ht)] with s hs
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _ hs _) (abs_nonneg _)
  exact ae_of_all _ fun _ => (continuous_const.mul
    ((hc _).comp (continuous_id'.sub continuous_const))).continuousAt

lemma grad_time (hc : ∀ y, Continuous (fun s => F s y)) (x) :
    Continuous (fun t => gradJ F t x) := by
  let K (s : ℝ) := (Ioc 0 s).indicator (fun r => gradient r (F (s-r)) x)
  have he : (fun t => gradJ F t x) = fun s => ∫ r, K s r := by
    ext s
    rw [gradJ,← integral_indicator measurableSet_Ioc]
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨T,h⟩ := exists_gt (max t 0)
  obtain ⟨ht,hT⟩ := max_lt_iff.mp h
  obtain ⟨B,hB,hb⟩ := hF.bound T hT
  refine continuousAt_of_dominated (F := K) (bound := (Ioc 0 T).indicator (weightBound B))
    (.of_forall fun s => ((hF.gradient_lag s x).indicator measurableSet_Ioc).aestronglyMeasurable)
    ?_ ((integrable_indicator_iff measurableSet_Ioc).mpr (weight_int B hT.le)) ?_
  · filter_upwards [gt_mem_nhds ht] with s hs
    exact ae_of_all _ fun r => by
      by_cases hr : r ∈ Ioc 0 s
      · unfold K
        rw [indicator_of_mem hr,indicator_of_mem (Ioc_subset_Ioc_right hs.le hr),Real.norm_eq_abs]
        exact gradient_bound (hb _ ((sub_le_self _ hr.1.le).trans hs.le)) _ _
      unfold K
      rw [indicator_of_notMem hr,norm_zero]
      exact indicator_nonneg (fun _ _ => weight_nonneg hB _) _
  have he' : ∀ᵐ r : ℝ ∂volume, r ≠ t := by simp [ae_iff]
  filter_upwards [he'] with r hr
  by_cases hrt : r ∈ Ioc 0 t
  · have hl := lt_of_le_of_ne hrt.2 hr
    refine (hF.fixed_gradient hc r t x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hl] with s hs
    exact indicator_of_mem (show r ∈ Ioc 0 s from ⟨hrt.1,hs.le⟩) _
  refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
  by_cases hp : 0 < r
  · have htr : t < r := lt_of_not_ge fun hle => hrt ⟨hp,hle⟩
    filter_upwards [gt_mem_nhds htr] with s hs
    exact indicator_of_notMem (show r ∉ Ioc 0 s from fun h' => hs.not_ge h'.2) _
  exact .of_forall fun s => indicator_of_notMem (show r ∉ Ioc 0 s from fun h' => hp h'.1) _

end Controlled
end StableHeat.Smoothing
