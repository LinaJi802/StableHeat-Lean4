import StableHeat.Secant.Slopes

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat

lemma reverse_chord (a x y : ℝ) : Mix.slope a y x = Mix.slope a x y := by
  unfold Mix.slope
  have h : Mix.chord a y x = fun r => Mix.chord a x y (1-r) := by
    funext r
    unfold Mix.chord
    rw [show y+r*(x-y) = x+(1-r)*(y-x) by ring]
  rw [h,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

lemma chord_at_zero {a z : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hz : 0 ≤ z) :
    Mix.slope a 0 z = z^(a-1) := by
  rcases hz.eq_or_lt with rfl | h
  · simp [Mix.slope_self,zero_rpow (sub_pos.mpr ha.1).ne']
  apply mul_right_cancel₀ h.ne'
  rw [← rpow_add_one h.ne',sub_add_cancel]
  simpa [zero_rpow (zero_lt_one.trans ha.1).ne'] using Mix.slope_id ha (le_refl (0:ℝ)) h.le

/-- The coefficient of the power on the right is exactly 1. -/
theorem chord_error {a x y : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (h : x ≤ y) :
    a*y^(a-1) - Mix.slope a x y ∈ Icc 0 ((y-x)^(a-1)) := by
  refine ⟨sub_nonneg.mpr (Mix.slope_bounds ha hx h).2,?_⟩
  rw [← Mix.slope_self,← reverse_chord a x y, ← chord_at_zero ha (sub_nonneg.mpr h)]
  unfold Mix.slope
  rw [← intervalIntegral.integral_sub (Mix.chord_int ha _ _) (Mix.chord_int ha _ _)]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((Mix.chord_int ha y y).sub (Mix.chord_int ha y x)) (Mix.chord_int ha _ _)
  intro r hr
  have hn : 0 ≤ y+r*(x-y) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr.2) (hx.trans h), mul_nonneg hr.1 hx]
  have hj : y+r*(x-y) ≤ y := by linarith only [mul_nonneg hr.1 (sub_nonneg.mpr h)]
  simp only [Mix.chord,sub_self,mul_zero,add_zero,zero_add,sub_zero,← mul_sub]
  rw [show r*(y-x)=y-(y+r*(x-y)) by ring]
  exact mul_le_mul_of_nonneg_left (diff_power ha hn hj) (zero_lt_one.trans ha.1).le

end Details

end Manuscript

#print axioms Manuscript.Details.reverse_chord
#print axioms Manuscript.Details.chord_error

