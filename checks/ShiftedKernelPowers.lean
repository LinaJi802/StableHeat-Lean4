import checks.ShiftedLaplaceBound

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

lemma squareKernel_nonnegative (ha : 1 < a) (hd : 0 ≤ d) (hr : 0 < r) :
    0 ≤ squareKernel a d r :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (rpow_le_rpow_of_nonpos hr (le_add_of_nonneg_right hd) (by linarith)))

lemma squareKernel_short (hd : 0 ≤ d) (hr : 0 < r) :
    squareKernel a d r ≤ r^(1-a) := by
  refine (mul_le_mul_of_nonneg_left
    (sub_le_self (r^(-1-a)) (rpow_nonneg (add_nonneg hr.le hd) (-1-a))) (sq_nonneg r)).trans_eq ?_
  rw [mul_comm,← rpow_add_natCast hr.ne']
  norm_num
  ring_nf

lemma squareKernel_long (ha : 1 < a) (hd : 0 < d) (hr : 0 < r) :
    squareKernel a d r ≤ (1+a)*d*r^(-a) := by
  let p := -1-a
  have hh := lt_add_of_pos_right r hd
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x => x^p) (fun x => p*x^(p-1)) hh
    (fun x hx => (hasDerivAt_rpow_const (p := p) (.inl (hr.trans_le hx.1).ne')).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_rpow_const (.inl (hr.trans hx.1).ne'))
  rw [add_sub_cancel_left,eq_div_iff hd.ne'] at he
  have hu := rpow_le_rpow_of_nonpos hr hc.1.le (show p-1 ≤ 0 by unfold p; linarith)
  have he' : squareKernel a d r = ((1+a)*d*r^2)*c^(p-1) := by
    change r^2*(r^p-(r+d)^p) = _
    rw [← neg_sub ((r+d)^p),← he]
    unfold p
    ring
  rw [he']
  refine (mul_le_mul_of_nonneg_left hu (by have hh' := zero_lt_one.trans ha; positivity)).trans_eq ?_
  rw [mul_assoc,show r^2*r^(p-1) = r^(-a) from ?_]
  rw [mul_comm,← rpow_add_natCast hr.ne']
  unfold p
  norm_num
  ring_nf

end Details

end Manuscript

#print axioms Manuscript.Details.squareKernel_nonnegative
#print axioms Manuscript.Details.squareKernel_short
#print axioms Manuscript.Details.squareKernel_long

