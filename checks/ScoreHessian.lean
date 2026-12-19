import checks.ShiftedScore

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma pair_component_bounds (p : ℝ × ℝ) : |p.1| ≤ ‖p‖ ∧ |p.2| ≤ ‖p‖ := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨le_max_left _ _,le_max_right _ _⟩

lemma shift_grad_bound (D ε : ℝ) (hA : 0 < A+ε) :
    ‖fderiv ℝ (shiftPhi q ε) (D,A)‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [shift_gradient q D ε hA,Real.norm_eq_abs,two_mul]
  exact (q.grad_le _ _ _ hA.le).trans
    (add_le_add (pair_component_bounds p).1 (pair_component_bounds p).2)

lemma shift_grad_change (x y ε : ℝ) (hA : 0 < A+ε) (hw : 0 < w+ε) :
    ‖fderiv ℝ (shiftPhi q ε) (y,w) - fderiv ℝ (shiftPhi q ε) (x,A)‖ ≤
      8/q.σ (A+ε)*‖(y,w)-(x,A)‖ := by
  have hp := q.σ_pos hA
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  have h := pair_component_bounds ((y,w)-(x,A))
  change ‖fderiv ℝ (shiftPhi q ε) (y,w) p - fderiv ℝ (shiftPhi q ε) (x,A) p‖ ≤ _
  rw [Real.norm_eq_abs,shift_gradient q x ε hA,
    shift_gradient q y ε hw]
  exact gradient_change q hA hw h.1 (by rw [add_sub_add_right_eq_sub]; exact h.2)
    _ _ (pair_component_bounds p).1 (pair_component_bounds p).2

lemma shift_hessian (D ε : ℝ) (hA : 0 < A+ε) :
    ‖fderiv ℝ (fderiv ℝ (shiftPhi q ε)) (D,A)‖ ≤ 8/q.σ (A+ε) := by
  have hp := q.σ_pos hA
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.2+ε) (D,A) :=
    (continuous_snd.add continuous_const).continuousAt
  filter_upwards [hc.eventually (Ioi_mem_nhds hA)] with p h
  exact shift_grad_change q D p.1 ε hA h

end Details

end Manuscript

#print axioms Manuscript.Details.shift_grad_bound
#print axioms Manuscript.Details.shift_grad_change
#print axioms Manuscript.Details.shift_hessian

