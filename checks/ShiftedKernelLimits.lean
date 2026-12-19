import checks.ShiftedKernelPowers

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

open Asymptotics

lemma squareKernel_scale (hd : 0 < d) (hr : 0 < r) (a : ℝ) :
    d * squareKernel a d (d*r) = d^(2-a) * squareKernel a 1 r := by
  have he : d^(2-a) = d^(-1-a)*d^3 := by
    rw [← rpow_add_natCast hd.ne']
    congr 1
    norm_num
    ring
  unfold squareKernel
  rw [he,show d*r+d = d*(r+1) by ring,mul_rpow hd.le hr.le,
    mul_rpow hd.le (by positivity : 0 ≤ r+1)]
  ring

theorem squareKernel_limits (ha : 1 < a) (hd : 0 < d) :
    (squareKernel a d =O[𝓝[>] 0] (fun r : ℝ => r^(1-a))) ∧
    (squareKernel a d =O[atTop] (fun r : ℝ => r^(-a))) := by
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h := mem_Ioi.mp hr
    rw [Real.norm_eq_abs,abs_of_nonneg (squareKernel_nonnegative ha hd.le h),
      one_mul,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg h.le _)]
    exact squareKernel_short hd.le h
  refine IsBigO.of_bound ((1+a)*d) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (squareKernel_nonnegative ha hd.le hr),
    Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hr.le _)]
  exact squareKernel_long ha hd hr

end Details

end Manuscript

#print axioms Manuscript.Details.squareKernel_scale
#print axioms Manuscript.Details.squareKernel_limits

