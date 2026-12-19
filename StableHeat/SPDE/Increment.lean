import StableHeat.SPDE.Duhamel

/-!
# From the mild equation to integrated time increments

Two applications of Fubini and the Gaussian generator formula suffice.
In particular the argument never differentiates the initial data.
-/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat
variable {u F : Surface} {B t : ℝ}

lemma triangle (hm : Measurable (Function.uncurry F)) (hb : ∀ s r, |F s r| ≤ B) (t : ℝ) :
    (∫ s in Ioc 0 t, ∫ r in Ioc 0 s, F s r) =
      ∫ r in Ioc 0 t, ∫ s in Ioc r t, F s r := by
  let μ := volume.restrict (Ioc (0:ℝ) t)
  let G := fun s r => if r ≤ s then F s r else 0
  have hi : Integrable (Function.uncurry G) (μ.prod μ) := by
    refine .of_bound (hm.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const).aestronglyMeasurable B (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,G,Real.norm_eq_abs]
    split
    · exact hb _ _
    · exact (abs_zero.le.trans ((abs_nonneg _).trans (hb 0 0)))
  apply Eq.trans _ ((integral_integral_swap hi).trans _)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have e : Iic s ∩ Ioc 0 t = Ioc 0 s := by
      ext r
      simp only [mem_inter_iff,mem_Iic,mem_Ioc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hs.2⟩⟩
    change _ = ∫ r, (Iic s).indicator (F s) r ∂μ
    rw [integral_indicator measurableSet_Iic]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iic,e]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have e : Ici r ∩ Ioc 0 t = Icc r t := by
      ext s
      simp only [mem_inter_iff,mem_Ici,mem_Ioc,mem_Icc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hr.1.trans_le h.1,h.2⟩⟩
    change (∫ s, (Ici r).indicator (fun z => F z r) s ∂μ) = _
    rw [integral_indicator measurableSet_Ici]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ici,e,integral_Icc_eq_integral_Ioc]

lemma Field.back_int (h : Field F) (t x) :
    IntegrableOn (back F t x) (Ioc 0 t) := by
  obtain ⟨B,_,hb⟩ := h.bound
  exact Integrable.of_bound (param_P ((measurable_const (a := t)).sub measurable_id) (measurable_const (a := x))
    h.meas).aestronglyMeasurable B (ae_of_all _ fun r => by
      rw [Real.norm_eq_abs]; exact P_bound (hb r) _ _)

lemma Field.J_triangle (h : Field F) (t x : ℝ) :
    (∫ s in Ioc 0 t, 1/2 * J F s x) = ∫ r in Ioc 0 t, ∫ s in Ioc r t, 1/2 * back F s x r := by
  obtain ⟨B,hB,hb⟩ := h.bound
  let A := fun s r => 1/2 * back F s x r
  have hm : Measurable (Function.uncurry A) :=
    measurable_const.mul ((joint_back h.meas).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  have hu (s r) : |A s r| ≤ 1/2*B := by
    unfold A
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
    exact mul_le_mul_of_nonneg_left (P_bound (hb r) _ _) (by norm_num)
  unfold J
  simp only [← integral_const_mul]
  exact triangle hm hu t

lemma Smooth.heat_shift {f : ℝ → ℝ} (h : Smooth f) {r t : ℝ} (hr : r ≤ t) (x : ℝ) :
    (∫ s in Ioc r t, 1/2 * P (s-r) (lap f) x) = P (t-r) f x - f x := by
  have e := intervalIntegral.integral_comp_sub_right (a := r) (b := t)
    (fun z => 1/2 * P z (lap f) x) r
  rw [sub_self,intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hr)] at e
  exact e.trans (h.heat_increment (sub_nonneg.mpr hr) _)

lemma Field.J_increment (h : Field F) (hl : Field (Lap F)) (hs : ∀ r, Smooth (F r))
    (t x : ℝ) :
    (∫ s in Ioc 0 t, 1/2 * J (Lap F) s x) = J F t x - ∫ s in Ioc 0 t, F s x := by
  rw [hl.J_triangle,J,← integral_sub (h.back_int t x) ((h.time x).integrableOn_Ioc)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [back,Lap]
  exact (hs r).heat_shift hr.2 x

lemma Duhamel.increment (d : Duhamel u F) (dl : Duhamel (Lap u) (Lap F))
    (hl : Field (Lap u)) (hF : Field F) (hg : Field (Lap F))
    (hs : Smooth (u 0)) (hsF : ∀ r, Smooth (F r)) (ht : 0 ≤ t) (x) :
    (∫ r in Ioc 0 t, 1/2 * Lap u r x - F r x) = u t x - u 0 x := by
  have eq : (∫ r in Ioc 0 t, 1/2 * J (Lap F) r x) =
      (∫ r in Ioc 0 t, 1/2 * P r (lap (u 0)) x) -
      ∫ r in Ioc 0 t, 1/2 * Lap u r x := by
    rw [← integral_sub ((P_time hs.lap_bb hs.lap_cont x).integrableOn_Ioc.const_mul _)
      ((hl.time x).integrableOn_Ioc.const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [dl _ hr.1.le]
    change _ = 1/2 * P r (Lap u 0) x - _
    ring
  rw [hF.J_increment hg hsF,hs.heat_increment ht] at eq
  rw [integral_sub ((hl.time x).integrableOn_Ioc.const_mul _) ((hF.time x).integrableOn_Ioc),
    d _ ht]
  linarith

lemma Duhamel.mollified {η : ℝ → ℝ} (d : Duhamel u F) (hu : Field u) (hF : Field F)
    (he : Test η) (ht : 0 ≤ t) (x) :
    (∫ r in Ioc 0 t, 1/2 * Lap (smoothen η u) r x - smoothen η F r x) =
      smoothen η u t x - smoothen η u 0 x := by
  refine (d.smooth hu hF he).increment ?_ ?_ (hF.smooth he) ?_
    (he.mollify_smooth (hu.bb 0)) (fun r => he.mollify_smooth (hF.bb r)) ht x
  · rw [hu.smooth_lap he,hF.smooth_lap he]
    exact d.smooth hu hF he.lap_test
  · rw [hu.smooth_lap he]; exact hu.smooth he.lap_test
  · rw [hF.smooth_lap he]; exact hF.smooth he.lap_test

end StableHeat.SPDE
