import StableHeat.SPDE.Generator
import StableHeat.SPDE.Surface
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Space mollification. The derivative bounds may depend on the mollifier. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat
variable {η f : ℝ → ℝ} {B : ℝ} {u : Surface}

def mollify (η f : ℝ → ℝ) (x : ℝ) := ∫ y, η y * f (x-y)
def L (η : ℝ → ℝ) := ∫ y, |η y|
def smoothen (η : ℝ → ℝ) (u : Surface) : Surface := fun t => mollify η (u t)

lemma L_nn (η) : 0 ≤ L η := integral_nonneg fun _ => abs_nonneg _

lemma local_bb (h : BB f) : LocallyIntegrable f volume := by
  apply locallyIntegrable_iff.mpr
  intro k hk
  let : IsFiniteMeasure (volume.restrict k) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  exact h.integrable

namespace Test
lemma dint (h : Test η) : Test (deriv η) :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2,h.2.deriv⟩

lemma lap_test (h : Test η) : Test (lap η) := h.dint.dint
lemma integrable (h : Test η) : Integrable η := h.1.continuous.integrable_of_hasCompactSupport h.2

lemma bound_mollify (h : Test η) (hb : ∀ x, |f x| ≤ B) (x : ℝ) :
    |mollify η f x| ≤ L η * B := by
  rw [mollify,← Real.norm_eq_abs,L,← integral_mul_const]
  apply norm_integral_le_of_norm_le (h.integrable.abs.mul_const _)
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

lemma mollify_d (h : Test η) (hf : BB f) :
    deriv (mollify η f) = mollify (deriv η) f := by
  ext x
  exact (h.2.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (h.1.of_le (by simp)) (local_bb hf) x).deriv

lemma mollify_lap (h : Test η) (hf : BB f) :
    lap (mollify η f) = mollify (lap η) f := by
  rw [lap,h.mollify_d hf,h.dint.mollify_d hf]
  rfl

lemma mollify_smooth (h : Test η) (hf : BB f) : Smooth (mollify η f) := by
  obtain ⟨B,hb⟩ := hf.bound
  have hB := (abs_nonneg _).trans (hb 0)
  refine ⟨h.2.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) h.1 (local_bb hf),
    max (L η * B) (max (L (deriv η) * B) (L (lap η) * B)),
    (mul_nonneg (L_nn _) hB).trans (le_max_left _ _),fun x => ?_⟩
  rw [h.mollify_d hf,h.mollify_lap hf]
  exact ⟨(h.bound_mollify hb x).trans (le_max_left _ _),
    (h.dint.bound_mollify hb x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (h.lap_test.bound_mollify hb x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Test

def approx (n : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨1/((n:ℝ)+1),2/((n:ℝ)+1),by positivity,div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
def eta (n : ℕ) := (approx n).normed volume

lemma eta_test (n) : Test (eta n) :=
  ⟨(approx n).contDiff_normed,(approx n).hasCompactSupport_normed⟩
lemma eta_nn (n x) : 0 ≤ eta n x := (approx n).nonneg_normed _
lemma eta_one (n) : L (eta n) = 1 := by
  simp only [L,abs_of_nonneg (eta_nn n _)]
  exact (approx n).integral_normed

lemma eta_limit (hc : Continuous f) (x) :
    Tendsto (fun n => mollify (eta n) f x) atTop (𝓝 (f x)) := by
  have hr : Tendsto (fun n => (approx n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr hc x

structure Field (u : Surface) : Prop where
  meas : Measurable (Function.uncurry u)
  space : ∀ t, Continuous (u t)
  time : ∀ x, Continuous (fun t => u t x)
  bound : ∃ B ≥ 0, ∀ t x, |u t x| ≤ B

namespace Field
lemma bb (h : Field u) (r) : BB (u r) := by
  obtain ⟨B,_,hb⟩ := h.bound
  exact ⟨(h.space r).measurable,B,hb r⟩

lemma smooth (h : Field u) (he : Test η) : Field (smoothen η u) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨?_,fun r => (he.mollify_smooth (h.bb r)).smooth.continuous,fun x => ?_,
    L η*B,mul_nonneg (L_nn _) hB,fun t => he.bound_mollify (hb t)⟩
  · apply param_integral (μ := volume) (h := fun (z : ℝ × ℝ) y => η y * u z.1 (z.2-y))
    exact (he.meas.comp measurable_snd).mul (h.meas.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)))
  · refine continuous_of_dominated (F := fun t y => η y * u t (x-y))
      (fun t => (he.meas.mul ((h.space t).measurable.comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (fun t => ae_of_all _ fun y => ?_) (he.integrable.abs.mul_const B)
      (ae_of_all _ fun y => continuous_const.mul (h.time _))
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)

lemma smooth_lap (h : Field u) (he : Test η) :
    Lap (smoothen η u) = smoothen (lap η) u := funext fun r => he.mollify_lap (h.bb r)

lemma power {a : ℝ} (h : Field u) (ha : 0 ≤ a) (hn : ∀ t x, 0 ≤ u t x) :
    Field (SPDE.power a u) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨h.meas.pow_const _,fun t => (h.space t).rpow_const fun _ => .inr ha,
    fun x => (h.time x).rpow_const fun _ => .inr ha,B^a,rpow_nonneg hB _,fun t x => ?_⟩
  rw [SPDE.power,abs_of_nonneg (rpow_nonneg (hn t x) _)]
  exact rpow_le_rpow (hn t x) ((le_abs_self _).trans (hb _ _)) ha

end Field

lemma field_function {a : ℝ} (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (hc : Continuous f) :
    Field (functionV a f) := by
  obtain ⟨B,hb⟩ := h.bound
  exact ⟨(h.mild ha).meas,h.continuous_space ha hc,h.continuous_time ha hc,
    B,(abs_nonneg _).trans (hb 0),h.estimate ha hb⟩

end StableHeat.SPDE
