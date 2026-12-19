import checks.SmoothedState

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

lemma scaled_slope (z : ℝ) (hz : 0 ≤ z) :
    exp (-(2*z)) * |2*z-1/2| ≤ 2*exp (-z) := by
  have h : |2*z-1/2| ≤ 2*exp z := by
    apply abs_le.mpr
    constructor <;> linarith only [hz, add_one_le_exp z]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,show -(2*z)+z = -z by ring]

theorem slope_gaussian (ht : 0 < t) (x : ℝ) :
    ‖kernelSlope t x‖ ≤ 4/t * K (2*t) x := by
  have hp := Form.Z_pos
  let z := x^2/(2*(2*t))
  have h : x^2/(2*t) = 2*z := by unfold z; field_simp
  have hz : 0 ≤ z := by unfold z; positivity
  have hr : √(2*t) ≤ 2*√t := by
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    gcongr; exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb : Form.Z/√t/t*2 ≤ 4/t*(Form.Z/√(2*t)) := by
    have hs := sqrt_pos.mpr ht
    have hs' : 0 < √(2*t) := by positivity
    field_simp
    rw [mul_comm t 2]
    linarith only [hr]
  rw [Real.norm_eq_abs,kernelSlope,abs_mul,abs_of_pos (by positivity : 0 < Form.Z/√t/t),
    abs_mul,abs_of_pos (exp_pos _),neg_div,h,K,neg_div]
  apply (mul_le_mul_of_nonneg_left (scaled_slope z hz) (by positivity : 0 ≤ Form.Z/√t/t)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (exp_pos _).le

end Details

end Manuscript

#print axioms Manuscript.Details.scaled_slope
#print axioms Manuscript.Details.slope_gaussian

