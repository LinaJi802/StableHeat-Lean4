import checks.SegmentGradient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma jump_quadratic (x : ℝ) (hA : 0 < A) (he : |e| ≤ j) :
    q.rem x A (x+e) (A+j) ≤ 4/q.σ A*j^2 := by
  have hj := (abs_nonneg _).trans he
  let F := fun t => 4/q.σ A*j^2*t^2 + t*q.grad x A e j - q.φ (x+t*e) (A+t*j)
  let G := fun t => 8/q.σ A*t*j^2 + q.grad x A e j - q.grad (x+t*e) (A+t*j) e j
  have hd (t) (ht : 0 ≤ t) : HasDerivAt F (G t) t := by
    have hh := ((((hasDerivAt_id' t).pow 2).const_mul (4/q.σ A*j^2)).add
      ((hasDerivAt_id' t).mul_const (q.grad x A e j))).sub
        (phi_along q x e j t (add_pos_of_pos_of_nonneg hA (mul_nonneg ht hj)))
    unfold F G
    convert hh using 1
    push_cast
    ring
  have hi (t) (ht : t ∈ interior (Ici (0:ℝ))) : 0 ≤ t := interior_subset ht
  have hm : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hi t ht)).hasDerivWithinAt) ?_
    intro t ht
    unfold G
    linarith only [grad_along q x hA he (hi t ht)]
  have hv := hm (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1)) zero_le_one
  simp only [F,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,one_pow,one_mul,
    mul_one] at hv
  rw [Tune.rem,add_sub_cancel_left,add_sub_cancel_left]
  linarith only [hv]

end Details

end Manuscript

#print axioms Manuscript.Details.jump_quadratic

