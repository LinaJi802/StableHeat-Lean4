import StableHeat.SPDE.Mollify

/-! Commuting the heat and inhomogeneous heat operators with space smoothing. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat
variable {η f g : ℝ → ℝ} {u F : Surface} {B : ℝ}

lemma Test.int_mul (he : Test η) (hf : BB f) (x : ℝ) :
    Integrable (fun y => η y * f (x-y)) := by
  obtain ⟨B,hb⟩ := hf.bound
  refine (he.integrable.abs.mul_const B).mono' (he.meas.mul
    (hf.meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

lemma Test.mollify_sub (he : Test η) (hf : BB f) (hg : BB g) (x) :
    mollify η (fun y => f y - g y) x = mollify η f x - mollify η g x := by
  simp only [mollify,mul_sub]
  exact integral_sub (he.int_mul hf _) (he.int_mul hg _)

lemma Test.interchange {ν : Measure ℝ} [IsFiniteMeasure ν] (he : Test η)
    (hm : Measurable (Function.uncurry u)) (hb : ∀ r y, |u r y| ≤ B) (x) :
    mollify η (fun z => ∫ r, u r z ∂ν) x = ∫ r, mollify η (u r) x ∂ν := by
  simp only [mollify,← integral_const_mul]
  apply integral_integral_swap
  refine ((he.integrable.abs.mul_const B).comp_fst ν).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((he.meas.comp measurable_fst).mul (hm.comp (measurable_snd.prodMk
      (measurable_const.sub measurable_fst)))).aestronglyMeasurable
  · simp only [Function.uncurry,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)

lemma Test.mollify_P (he : Test η) (hf : BB f) (t x) :
    mollify η (P t f) x = P t (mollify η f) x := by
  obtain ⟨B,hb⟩ := hf.bound
  have e := he.interchange (ν := Form.m) (u := fun r y => f (y+√t*r))
    (hf.meas.comp (measurable_snd.add (measurable_const.mul measurable_fst)))
    (B := B) (fun _ _ => hb _) x
  unfold P
  rw [e]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by simp only [mollify,sub_add_eq_add_sub]

lemma Field.J_bb (h : Field F) (t : ℝ) : BB (J F t) := by
  obtain ⟨B,_,hb⟩ := h.bound
  refine ⟨param_integral (h := fun x r => back F t x r) (μ := volume.restrict (Ioc 0 t))
    ((joint_back h.meas).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)),
    B * (volume.restrict (Ioc 0 t)).real univ,fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun r => by
    rw [Real.norm_eq_abs]
    exact P_bound (hb r) _ _)

lemma Field.mollify_J (h : Field F) (he : Test η) (t x) :
    mollify η (J F t) x = J (smoothen η F) t x := by
  obtain ⟨B,_,hb⟩ := h.bound
  have e := he.interchange (ν := volume.restrict (Ioc 0 t)) (u := fun r y => back F t y r)
    ((joint_back h.meas).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
    (B := B) (fun r y => P_bound (hb r) _ _) x
  refine e.trans (integral_congr_ae (ae_of_all _ fun r => ?_))
  exact he.mollify_P (h.bb _) _ _

def Duhamel (u F : Surface) := ∀ t ≥ 0, ∀ x, u t x = P t (u 0) x - J F t x

lemma duhamel_function {a : ℝ} (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) :
    Duhamel (functionV a f) (power a (functionV a f)) := by
  intro t _ x
  rw [h.eqn ha,functionV_zero]
  rfl

lemma Duhamel.smooth (d : Duhamel u F) (hu : Field u) (hF : Field F) (he : Test η) :
    Duhamel (smoothen η u) (smoothen η F) := by
  intro t ht x
  unfold smoothen
  rw [show u t = _ from funext (d t ht),he.mollify_sub ((hu.bb 0).propagate t) (hF.J_bb _),
    he.mollify_P (hu.bb 0),hF.mollify_J he]
  rfl

end StableHeat.SPDE
