import StableHeat.Levy.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Changes of scale for nonnegative integrals. Infinite values are
allowed, so the identities are also usable to prove integrability. -/
noncomputable section
namespace StableHeat.Levy
open Set Real Filter Topology MeasureTheory
open scoped ENNReal
variable {a c : ℝ}

lemma affine_integral (hc : 0 < c) (x : ℝ) (f : ℝ → ℝ) :
    (∫ z, f z) = c * ∫ z, f (x+c*z) := by
  have he := Measure.integral_comp_mul_left (fun y => f (x+y)) c
  rw [he,abs_of_pos (inv_pos.mpr hc),smul_eq_mul,integral_add_left_eq_self,
    ← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

lemma affine_lintegral (hc : 0 < c) (x : ℝ) {f : ℝ → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ z, f z) = ENNReal.ofReal c * ∫⁻ z, f (x+c*z) := by
  have he := lintegral_map (hm.comp (measurable_const (a := x) |>.add measurable_id'))
    (μ := volume) (g := fun y : ℝ => c*y) (by fun_prop)
  simp only [Function.comp_apply,Pi.add_apply,Real.map_volume_mul_left hc.ne',lintegral_smul_measure,
    smul_eq_mul,abs_of_pos (inv_pos.mpr hc),lintegral_add_left_eq_self] at he
  rw [← he,← mul_assoc,← ENNReal.ofReal_mul hc.le,mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one,one_mul]

lemma pos_lintegral (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ z in Ioi (0:ℝ), f z) = ENNReal.ofReal c * ∫⁻ z in Ioi (0:ℝ), f (c*z) := by
  have he := affine_lintegral hc 0 (hm.indicator (measurableSet_Ioi (a := 0)))
  have hp (z : ℝ) : c*z ∈ Ioi (0:ℝ) ↔ 0 < z :=
    (mul_pos_iff_of_pos_left hc)
  simp only [zero_add,lintegral_indicator measurableSet_Ioi] at he
  rw [he,← lintegral_indicator measurableSet_Ioi]
  congr 1
  exact lintegral_congr fun z => by simp only [indicator,hp,mem_Ioi]

lemma dilate (hc : 0 < c) (a : ℝ) {f : ℝ → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ z, f z ∂nu a) = ENNReal.ofReal (c^(-a)) * ∫⁻ z, f (c*z) ∂nu a := by
  let k := fun z : ℝ => ENNReal.ofReal (cAlpha a * z^(-1-a))
  have hk : Measurable k := by unfold k; fun_prop
  rw [nu,lintegral_withDensity_eq_lintegral_mul _ hk hm,
    lintegral_withDensity_eq_lintegral_mul _ hk (show Measurable (fun z => f (c*z)) by fun_prop),
    pos_lintegral hc (hk.mul hm),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro z hz
  simp only [k,Pi.mul_apply,← mul_assoc]
  rw [← ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_mul (rpow_nonneg hc.le _),
    mul_rpow hc.le (le_of_lt hz)]
  have he : c * c^(-1-a) = c^(-a) := by
    rw [mul_comm,← rpow_add_one hc.ne',show -1-a+1 = -a by ring]
  rw [← he]
  ring_nf

end StableHeat.Levy
