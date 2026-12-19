import checks.SplitQuotient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a c h J v H x y : ℝ}

def curved (J h v y z : ℝ) :=
  Form.Z / √v * exp (-(3*(z-y)^2)/(8*v) + (3*J^2*h)/(2*v))

/-- The middle estimate at lines 913–922, retaining both terms in the exponent. -/
theorem curve_bound (hv : 0 < v) (hh : 0 < h)
    (hj : |x-y| ≤ J*√h) (z : ℝ) : K v (x-z) ≤ curved J h v y z := by
  have hd := (sq_le_sq₀ (abs_nonneg (x-y)) ((abs_nonneg _).trans hj)).mpr hj
  rw [sq_abs,mul_pow,sq_sqrt hh.le] at hd
  unfold K curved
  apply mul_le_mul_of_nonneg_left _ (div_nonneg Form.Z_pos.le (sqrt_nonneg _))
  rw [exp_le_exp]
  field_simp
  nlinarith only [hd, sq_nonneg ((z-y)-4*(x-y))]

lemma normalizer (_hv : 0 < v) : Form.Z / √v = 1 / √(2*π*v) := by
  rw [Form.Z,sqrt_mul (show 0 ≤ 2 * π by positivity),one_div,mul_inv,div_eq_mul_inv]

theorem curve_decay (hv : 0 < v) (hH : 0 < H)
    (hHv : 4*H/5 ≤ v) (hvH : v ≤ 5*H/4) (hhv : 4*h ≤ v) (J y z : ℝ) :
    curved J h v y z ≤ geom J * H^(-(1/2:ℝ)) * exp (-(3*(z-y)^2)/(10*H)) := by
  have hs : (√v)⁻¹ ≤ √2 * (√H)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (sqrt_pos_of_pos hH),inv_mul_eq_div,
      div_le_iff₀ (sqrt_pos_of_pos hv),← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt (by linarith)
  have h₁ : -(3*(z-y)^2)/(8*v) ≤ -(3*(z-y)^2)/(10*H) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hvH (sq_nonneg (z-y))]
  have h₂ : (3*J^2*h)/(2*v) ≤ J^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show 3*h ≤ 2*v by linarith) (sq_nonneg J)]
  rw [curved,exp_add, ← mul_assoc, mul_right_comm (Form.Z / √v),geom,rpow_neg hH.le,← sqrt_eq_rpow]
  refine mul_le_mul ?_ (exp_le_exp.mpr h₁) (exp_pos _).le ?_
  · rw [mul_right_comm (Form.Z * _),mul_assoc Form.Z,div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs Form.Z_pos.le)
      (exp_le_exp.mpr h₂) (exp_pos _).le (by have := Form.Z_pos; positivity)
  · have := Form.Z_pos
    positivity

end Details

end Manuscript

#print axioms Manuscript.Details.curve_bound
#print axioms Manuscript.Details.normalizer
#print axioms Manuscript.Details.curve_decay

