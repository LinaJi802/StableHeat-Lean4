import checks.JointConvexity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

theorem width_concave : ConcaveOn ℝ (Ici (0:ℝ)) q.σ := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy s t hs ht he
  change s*q.σ x + t*q.σ y ≤ q.σ (s*x+t*y)
  have hz : 0 ≤ s*x+t*y := add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  have h₁ := sub_nonneg.mp (q.tangent_nonneg hz hx)
  have h₂ := sub_nonneg.mp (q.tangent_nonneg hz hy)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hs)
    (mul_le_mul_of_nonneg_left h₂ ht)).trans_eq ?_
  linear_combination (q.σ (s*x+t*y)-q.slope (s*x+t*y)*(s*x+t*y))*he

theorem Phi_convex : ConvexOn ℝ (Set.univ ×ˢ Ici (0:ℝ)) (Phi q) := by
  refine ⟨convex_univ.prod (convex_Ici _),?_⟩
  rintro ⟨x,A⟩ hx ⟨y,B⟩ hy s t hs ht hst
  have h₁ : 0 ≤ A := hx.2
  have h₂ : 0 ≤ B := hy.2
  have hu : s*q.σ A+t*q.σ B ≤ q.σ (s*A+t*B) :=
    (width_concave q).2 h₁ h₂ hs ht hst
  have hp := add_nonneg (mul_nonneg hs (q.σ_nn h₁)) (mul_nonneg ht (q.σ_nn h₂))
  refine (width_order (s*x+t*y) hp hu).1.trans ?_
  exact smooth_convex.2 (Set.mem_univ (x,q.σ A)) (Set.mem_univ (y,q.σ B)) hs ht hst

theorem Phi_bounds (D) (ha : 0 ≤ A) : |D| - q.δ ≤ Phi q (D,A) ∧ Phi q (D,A) ≤ |D| :=
  ⟨sub_le_iff_le_add.mpr (q.abs_le_φ D ha),q.φ_le _ ha⟩

theorem Phi_lipschitz (x y) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |Phi q (x,b) - Phi q (y,c)| ≤ |x-y| + |b-c| := by
  have hx : |smoothAbs (q.σ b) x - smoothAbs (q.σ b) y| ≤ |x-y| := by
    rw [smoothAbs,smoothAbs,sub_sub_sub_cancel_right]
    refine (N_sub _ _ _ _).trans_eq ?_
    simp [N,sqrt_sq_eq_abs]
  exact (abs_sub_le _ (smoothAbs (q.σ b) y) _).trans (add_le_add hx
    ((width_lipschitz _ (q.σ_nn hb) (q.σ_nn hc)).trans (q.width_lip hc hb)))

end Details

end Manuscript

#print axioms Manuscript.Details.width_concave
#print axioms Manuscript.Details.Phi_convex
#print axioms Manuscript.Details.Phi_bounds
#print axioms Manuscript.Details.Phi_lipschitz

