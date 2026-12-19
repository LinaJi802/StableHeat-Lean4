import StableHeat.Heat.Comparison
import Mathlib.Analysis.MeanInequalitiesPow

/-! Semigroup, subadditivity and the positive-part comparison estimate. -/
noncomputable section
namespace StableHeat.Heat
open Set Real Filter Topology MeasureTheory
variable {a c t s : ℝ} {Q R u v w : SpaceTime}

lemma Within.add (hu : Within Q u) (hv : Within R v) :
    Within (fun t x => Q t x + R t x) (fun t x => u t x + v t x) :=
  ⟨hu.meas.add hv.meas,fun _ ht _ => add_nonneg (hu.nn _ ht _) (hv.nn _ ht _),
    fun _ ht _ => add_le_add (hu.le _ ht _) (hv.le _ ht _)⟩

lemma J_sum_le (hQ : Free Q) (hR : Free R) (H : Cap a (fun t x => Q t x + R t x) c)
    (hu : Within Q u) (hv : Within R v) (ht : 0 < t) (x) :
    J (tilted a c (fun r y => u r y + v r y)) t x ≤
    J (tilted a c u) t x + J (tilted a c v) t x := by
  have hu' := (H.mono hQ (fun _ hr _ => le_add_of_nonneg_right (hR.nonneg _ hr _))).tilted_bound hu
  have hv' := (H.mono hR (fun _ hr _ => le_add_of_nonneg_left (hQ.nonneg _ hr _))).tilted_bound hv
  have h' := H.tilted_bound (hu.add hv)
  have hi := Ek_rate H.pos
  have h₁ := hu'.back_integrable hQ hi ht x
  have h₂ := hv'.back_integrable hR hi ht x
  unfold J
  rw [← integral_add h₁ h₂]
  apply integral_mono_ae (h'.back_integrable H.free hi ht x) (h₁.add h₂)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp only [Pi.add_apply,back]
  rw [← P_add (hu'.bb hQ hr.1) (hv'.bb hR hr.1)]
  refine P_mono (h'.bb H.free hr.1) ((hu'.bb hQ hr.1).add (hv'.bb hR hr.1)) ?_ _ _
  intro y
  unfold tilted
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (E_pos _ _).le
  linarith [Real.add_rpow_le_rpow_add (hu.nn _ hr.1 y) (hv.nn _ hr.1 y) H.expnt.1.le]

theorem subadd (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hR : Free R)
    (hu : Mild a Q u) (hv : Mild a R v) (hw : Mild a (fun t x => Q t x + R t x) w)
    (ht : 0 < t) (x) : 0 ≤ w t x - u t x ∧ w t x - u t x ≤ v t x ∧ v t x ≤ R t x := by
  have h := monotone ha hQ (hQ.add hR) hu hw
    (fun _ hr _ => le_add_of_nonneg_right (hR.nonneg _ hr _)) ht x
  refine ⟨sub_nonneg.mpr h,?_,hv.within.le t ht x⟩
  obtain ⟨c,H⟩ := exists_cap ha (hQ.add hR)
  have Hq := H.mono hQ (fun _ hr _ => le_add_of_nonneg_right (hR.nonneg _ hr _))
  have Hr := H.mono hR (fun _ hr _ => le_add_of_nonneg_left (hQ.nonneg _ hr _))
  have hs (r) (hr : 0 < r) (y) : Q r y + R r y + J (tilted a c
      (fun t x => u t x + v t x)) r y ≤ E c r * (u r y + v r y) := by
    rw [mul_add]
    have h₁ : E c r*u r y = _ := Hq.tilt hu _ hr y
    have h₂ : E c r*v r y = _ := Hr.tilt hv _ hr y
    linarith [J_sum_le hQ hR H hu.within hv.within hr y]
  have e := compare_with H H hw.within (hu.within.add hv.within) (Free.constant le_rfl)
    (fun _ _ _ => by simp) (fun _ hr _ => (H.tilt hw _ hr _).le) hs ht x
  linarith

theorem positive_part {f g : ℝ → ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : BB f) (hg : BB g) (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x)
    (hu : Mild a (datum f) u) (hv : Mild a (datum g) v) (ht : 0 < t) (x) :
    max (u t x - v t x) 0 ≤ P t (fun y => max (f y - g y) 0) x := by
  let d y := max (f y-g y) 0
  have hd : BB d := by
    obtain ⟨C,hC⟩ := (hf.sub hg).bound
    refine BB.of_nonneg ((hf.meas.sub hg.meas).max measurable_const) (fun y =>
      le_max_right _ _) (C := C) ?_
    exact fun y => max_le ((le_abs_self _).trans (hC y)) ((abs_nonneg _).trans (hC y))
  have hp (y) : 0 ≤ d y := le_max_right _ _
  refine max_le (comparison ha (Free.of_function hf hn) (Free.of_function hg hm)
    hu hv (Free.of_function hd hp) ?_ ht x) (P_nonneg hp t x)
  intro r _ y
  unfold datum
  rw [← P_add hg hd]
  exact P_mono hf (hg.add hd) (fun z => by linarith [show f z - g z ≤ d z from le_max_left _ _]) _ _

lemma Mild.shift (hu : Mild a Q u) (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hs : 0 < s) :
    Mild a (datum (u s)) (fun t => u (t+s)) := by
  refine .of_standard a (hu.meas.comp (show Measurable
    (fun z : ℝ × ℝ => (z.1+s,z.2)) from by fun_prop))
    (fun t ht => hu.nn _ (by linarith)) ?_
  intro t ht x
  rw [hu.restart ha hQ hs (by linarith : s ≤ t+s),add_sub_cancel_right,
    ← intervalIntegral.integral_of_le ht.le]
  congr 1
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := t)
    (fun z => P (t+s-z) (fun y => u z y ^ a) x) s
  simpa only [add_sub_add_right_eq_sub,zero_add] using h.symm

theorem flow (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q)
    (hu : Mild a Q u) (hs : 0 < s) (hv : Mild a (datum (u s)) v) (ht : 0 < t) :
    v t = u (t+s) :=
  unique ha (Free.of_function (hu.within.bb hQ hs) (hu.nn _ hs)) hv (hu.shift ha hQ hs) ht

end StableHeat.Heat
