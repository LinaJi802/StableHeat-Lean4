import checks.GaussianL2Limit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
lemma H_lipschitz (ha : a ∈ Ioo (1:ℝ) 2) (hs : s ≤ b) (ht : t ≤ b) (x) :
    ‖H a t x - H a s x‖ ≤ derivBound a b * ‖t-s‖ :=
  (convex_Iic b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => H a r x) (f' := fun r => Hdot a r x) (C := derivBound a b)
    (x := s) (y := t) (fun r _ => (H_deriv ha r x).hasDerivWithinAt)
    (fun r hr => Hdot_bound ha (s := r) (t := b) hr x) hs ht

lemma slope_bound (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) (hr : r ≠ 0) (hr' : r < 1) (x) :
    |r⁻¹ * (H a (t+r) x - H a t x) - Hdot a t x| ≤
      derivBound a (t+1) + derivBound a (t+1) := by
  have ht : t ≤ t+1 := by linarith
  have h := H_lipschitz ha ht (show t+r ≤ t+1 by linarith) x
  rw [Real.norm_eq_abs,add_sub_cancel_left,Real.norm_eq_abs] at h
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_inv]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [mul_left_comm,inv_mul_cancel₀ (abs_ne_zero.mpr hr),mul_one]
  rw [← Real.norm_eq_abs]
  exact Hdot_bound ha ht x

theorem strong_evolution (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) :
    HasDerivAt (state ha) (tangent ha t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let B := derivBound a (t+1)
  refine entry_limit (F := fun r x => r⁻¹ * (H a (t+r) x - H a t x)) ?_
    (tangent_ae ha t) (memLp_const (B+B)) ?_ ?_
  · intro r
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [Lp.coeFn_sub (state ha (t+r)) (state ha t),state_ae ha (t+r),
      state_ae ha t] with x h h₁ h₂
    rw [Pi.smul_apply,smul_eq_mul,h,Pi.sub_apply,h₁,h₂]
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show (0:ℝ) < 1 by norm_num))] with r hr hr'
    exact slope_bound ha t hr hr'
  intro x
  simpa only [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (H_deriv ha t x)

theorem state_continuous (ha : a ∈ Ioo (1:ℝ) 2) : Continuous (state ha) :=
  continuous_iff_continuousAt.mpr fun t => (strong_evolution ha t).continuousAt

end Projection

end Manuscript

#print axioms Manuscript.Projection.H_lipschitz
#print axioms Manuscript.Projection.slope_bound
#print axioms Manuscript.Projection.strong_evolution
#print axioms Manuscript.Projection.state_continuous

