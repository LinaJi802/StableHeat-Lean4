import StableHeat.Heat.Free

/-!
# Bounds for integrals along a backward heat kernel

The space-time bound is relative to a free heat evolution Q. This ensures
integrability up to zero even for initial measures with atoms.
-/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory Filter Topology
variable {Q F G : SpaceTime} {r s t x : ℝ} {h : ℝ → ℝ}

structure Rate (h : ℝ → ℝ) : Prop where
  meas : Measurable h
  nn : ∀ t > 0, 0 ≤ h t
  int : ∀ t > 0, IntervalIntegrable h volume 0 t

structure Control (F Q : SpaceTime) (h : ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  bound : ∀ s > 0, ∀ y, |F s y| ≤ h s * Q s y

def back (F : SpaceTime) (t x s : ℝ) : ℝ := P (t-s) (F s) x
def J (F : SpaceTime) (t x : ℝ) := ∫ s in Ioc 0 t, back F t x s

lemma J_eq (F : SpaceTime) (x) (ht : 0 ≤ t) :
    J F t x = ∫ s in 0..t, back F t x s := (intervalIntegral.integral_of_le ht).symm

lemma back_meas (hF : Measurable (Function.uncurry F)) (t x) : Measurable (back F t x) :=
  param_P (measurable_const.sub measurable_id) measurable_const hF

lemma joint_back (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => back F z.1.1 z.1.2 z.2) := by
  apply param_P (F := fun z : (ℝ × ℝ) × ℝ => F z.2) (by fun_prop) (by fun_prop)
  exact hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

lemma J_meas (hF : Measurable (Function.uncurry F)) : Measurable (Function.uncurry (J F)) := by
  have e : Function.uncurry (J F) = fun p : ℝ × ℝ =>
      ∫ s, if 0 < s ∧ s ≤ p.1 then back F p.1 p.2 s else 0 := by
    ext p
    simp only [Function.uncurry,J,← integral_indicator measurableSet_Ioc,indicator,mem_Ioc]
  rw [e]
  apply param_integral
  exact (joint_back hF).ite
    (by
      change MeasurableSet ({a : (ℝ × ℝ) × ℝ | 0 < a.2} ∩ {a | a.2 ≤ a.1.1})
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))) measurable_const

lemma Rate.set (hh : Rate h) (ht : 0 < t) : IntegrableOn h (Ioc 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp (hh.int _ ht)

lemma Rate.scale (hh : Rate h) {c : ℝ} (hc : 0 ≤ c) : Rate (fun t => c*h t) :=
  ⟨measurable_const.mul hh.meas,fun _ ht => mul_nonneg hc (hh.nn _ ht),
    fun _ ht => (hh.int _ ht).const_mul _⟩

lemma Rate.weighted (hh : Rate h) {A : ℝ → ℝ} (ca : Continuous A)
    (ha : ∀ t, 0 ≤ A t) : Rate (fun t => A t * h t) :=
  ⟨ca.measurable.mul hh.meas,fun _ ht => mul_nonneg (ha _) (hh.nn _ ht),
    fun _ ht => (hh.int _ ht).continuousOn_mul ca.continuousOn⟩

namespace Control
variable (hF : Control F Q h) (hQ : Free Q)
include hF hQ

lemma bb (hs : 0 < s) : BB (F s) := by
  obtain ⟨C,hC⟩ := ((hQ.bb hs).scale (h s)).bound
  exact ⟨slice hF.meas _,C,fun y => (hF.bound _ hs _).trans ((le_abs_self _).trans (hC y))⟩

lemma estimate (hs : 0 < s) (hst : s ≤ t) (x : ℝ) :
    P (t-s) (fun y => |F s y|) x ≤ h s * Q t x := by
  have he := P_mono (hF.bb hQ hs).norm ((hQ.bb hs).scale (h s)) (hF.bound _ hs) (t-s) x
  rwa [P_scale,hQ.advance hs hst] at he

lemma bound_back (hs : 0 < s) (hst : s ≤ t) (x : ℝ) :
    |back F t x s| ≤ h s * Q t x := (abs_P _ _ _).trans (hF.estimate hQ hs hst x)

lemma back_integrable (hh : Rate h) (ht : 0 < t) (x : ℝ) :
    IntegrableOn (back F t x) (Ioc (0:ℝ) t) := by
  apply ((hh.set ht).mul_const (Q t x)).mono' (back_meas hF.meas _ _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact hF.bound_back hQ hs.1 hs.2 _

lemma back_interval (hh : Rate h) (ht : 0 < t) (x : ℝ) :
    IntervalIntegrable (back F t x) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hF.back_integrable hQ hh ht x)

lemma J_bound (hh : Rate h) (ht : 0 < t) (x : ℝ) :
    |J F t x| ≤ (∫ s in 0..t, h s) * Q t x := by
  rw [intervalIntegral.integral_of_le ht.le,← integral_mul_const]
  unfold J
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hF.back_integrable hQ hh ht x).norm ((hh.set ht).mul_const _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact hF.bound_back hQ hs.1 hs.2 _

lemma J_bb (hh : Rate h) (ht : 0 < t) : BB (J F t) := by
  obtain ⟨C,hC⟩ := ((hQ.bb ht).scale (∫ s in 0..t, h s)).bound
  exact ⟨slice (J_meas hF.meas) _,C,fun y =>
    (hF.J_bound hQ hh ht y).trans ((le_abs_self _).trans (hC y))⟩

end Control
end StableHeat.Heat
