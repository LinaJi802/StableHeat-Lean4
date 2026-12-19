import checks.RootChord

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

lemma chord_cont (hr : 0 < r) : Continuous (chord r) := by
  unfold chord
  exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr.le)).sub
    (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr.le))

theorem chord_convex (hr : r ∈ Ioc (0:ℝ) 1) : ConvexOn ℝ (Icc 0 1) (chord r) := by
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _) (chord_cont hr.1).continuousOn ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (chord_deriv r hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun x hx => (chord_second r hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  change 0 ≤ deriv (deriv (chord r)) x
  rw [(chord_second r hx).deriv,chord]
  exact mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.1.le
      (sub_nonpos.mpr hr.2)) (by norm_num))
    (sub_nonpos.mpr (rpow_le_rpow_of_nonpos (by linarith [hx.2])
      (by linarith [hx.1]) (by linarith [hr.2])))

theorem chord_le (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    chord r t ≤ t := by
  have h := (chord_convex hr).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hz : chord r 0 = 0 := by simp [chord]
  have ho : chord r 1 = 1 := by norm_num [chord,zero_rpow hr.1.ne']
  simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,hz,ho] using h

end Details

end Manuscript

#print axioms Manuscript.Details.chord_cont
#print axioms Manuscript.Details.chord_convex
#print axioms Manuscript.Details.chord_le

