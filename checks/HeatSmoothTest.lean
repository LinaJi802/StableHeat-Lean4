import checks.HeatSpaceDerivatives

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

lemma heat_space_bound (ht : 0 < t) (x y) :
    |deriv (heatTest t x) y| ≤ Form.Z/√t * ((1+t)/t) := by
  let z := (y-x)^2/(2*t)
  have he : |y-x| ≤ (1+t)*exp z := by
    have hz : 0 ≤ z := by unfold z; positivity
    have huv : z * (2*t) = (y-x)^2 := div_mul_cancel₀ _ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp z) (by positivity : 0 ≤ 1+t))
    rw [← sq_abs] at huv
    nlinarith only [sq_nonneg (|y-x|-1),huv,hz,ht]
  have hp := Form.Z_pos
  rw [(heat_space ht x y).deriv,abs_mul,abs_of_pos (K_pos ht _),abs_div,abs_neg,
    abs_of_pos ht,K,neg_div,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ ht.le
  refine (mul_le_mul_of_nonneg_left he (exp_pos (-z)).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem heat_smooth_test (ht : 0 < t) (x) : SPDE.Smooth (heatTest t x) := by
  have hp := Form.Z_pos
  constructor
  · unfold heatTest K
    fun_prop
  refine ⟨Form.Z/√t + Form.Z/√t*((1+t)/t) + 2*(Form.Z/√t/t),by positivity,fun y => ?_⟩
  have hga := K_bound ht (y-x)
  have hgb := heat_space_bound ht x y
  have hgc := kernel_derivative_bound ht (y-x)
  rw [Real.norm_eq_abs,← heat_laplacian ht x y,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hgc
  have hu : |heatTest t x y| ≤ Form.Z/√t := (abs_of_pos (K_pos ht _)).le.trans hga
  have hv : 0 ≤ Form.Z/√t*((1+t)/t) := by positivity
  have hw : 0 ≤ Form.Z/√t/t := by positivity
  have hh : 0 ≤ Form.Z/√t := by positivity
  exact ⟨by linarith only [hu,hv,hw],by linarith only [hgb,hw,hh],by linarith only [hgc,hv,hh]⟩

end Details

end Manuscript

#print axioms Manuscript.Details.heat_space_bound
#print axioms Manuscript.Details.heat_smooth_test

