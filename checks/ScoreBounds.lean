import checks.ScoreHessian

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma shift_bounds (D ε : ℝ) (ha : 0 < A+ε) (hb : 0 < b) (h : b ≤ q.σ (A+ε)) :
    ContDiffAt ℝ 2 (shiftPhi q ε) (D,A) ∧
    ‖fderiv ℝ (shiftPhi q ε) (D,A)‖ ≤ 2 ∧
    ‖fderiv ℝ (fderiv ℝ (shiftPhi q ε)) (D,A)‖ ≤ 8/b :=
  ⟨shift_smooth q _ _ ha,shift_grad_bound q _ _ ha,(shift_hessian q _ _ ha).trans
    (div_le_div_of_nonneg_left (by norm_num) hb h)⟩

theorem shift_uniform (D ε : ℝ) (he : 0 < ε) (ha : 0 ≤ A) :
    ContDiffAt ℝ 2 (shiftPhi q ε) (D,A) ∧
    ‖fderiv ℝ (shiftPhi q ε) (D,A)‖ ≤ 2 ∧
    ‖fderiv ℝ (fderiv ℝ (shiftPhi q ε)) (D,A)‖ ≤ 8/q.σ ε :=
  shift_bounds q _ _ (add_pos_of_nonneg_of_pos ha he) (q.σ_pos he)
    (q.σ_mono he.le (le_add_of_nonneg_left ha))

theorem shift_segment (D ε : ℝ) (he : 0 ≤ ε) (ha : 0 < A) (hw : A ≤ w) :
    ContDiffAt ℝ 2 (shiftPhi q ε) (D,w) ∧
    ‖fderiv ℝ (shiftPhi q ε) (D,w)‖ ≤ 2 ∧
    ‖fderiv ℝ (fderiv ℝ (shiftPhi q ε)) (D,w)‖ ≤ 8/q.σ A :=
  shift_bounds q _ _ (add_pos_of_pos_of_nonneg (ha.trans_le hw) he) (q.σ_pos ha)
    (q.σ_mono ha.le (hw.trans (le_add_of_nonneg_right he)))

lemma gradient_upper (D : ℝ) (ha : 0 < A) (hw : A ≤ w) :
    ‖fderiv ℝ (Phi q) (y,w) - fderiv ℝ (Phi q) (D,A)‖ ≤ 8/q.σ A*‖(y,w)-(D,A)‖ := by
  let S := {p : ℝ × ℝ | A ≤ p.2}
  have hc : Convex ℝ S := by
    intro p hp r hr c d hc hd h
    change A ≤ c*p.2+d*r.2
    calc A = c*A+d*A := by rw [← add_mul,h,one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp hc) (mul_le_mul_of_nonneg_left hr hd)
  have he : shiftPhi q 0 = Phi q := by ext p; simp [shiftPhi,Phi]
  rw [← he]
  refine hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ (le_refl A) hw
  · intro p hp
    exact (((shift_segment q p.1 0 le_rfl ha hp).1.fderiv_right
      (m := 1) (by norm_num))).differentiableAt (by norm_num)
  · intro p hp
    exact (shift_segment q p.1 0 le_rfl ha hp).2.2

end Details

end Manuscript

#print axioms Manuscript.Details.shift_uniform
#print axioms Manuscript.Details.shift_segment
#print axioms Manuscript.Details.gradient_upper

