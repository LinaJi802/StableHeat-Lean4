import checks.WidthHessian

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma quotient_change (hb : 0 < b) (hc : 0 < c) (h : |y/c| ≤ 1) :
    |y/c - x/b| ≤ (|y-x| + |c-b|)/b := by
  apply (le_div_iff₀ hb).mpr
  have he : (y/c-x/b)*b = (y-x) - y/c * (c-b) := by field_simp; ring
  conv_lhs => rhs; rw [← abs_of_pos hb]
  rw [← abs_mul,he]
  exact (abs_sub _ _).trans (add_le_add le_rfl (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h))

lemma normals_change (hb : 0 < b) (hc : 0 < c) (hx : |y-x| ≤ k) (hu : |c-b| ≤ k) :
    |nx y c - nx x b| ≤ 3/b*k ∧ |ny y c - ny x b| ≤ 3/b*k := by
  have hn : |N y c-N x b| ≤ 2*k :=
    (N_sub _ _ _ _).trans ((N_le _ _).trans ((add_le_add hx hu).trans_eq (two_mul _).symm))
  have h₁ := N_pos x hb
  have h₂ := N_pos y hc
  have h₃ := (le_abs_self b).trans (abs_N₂ x b)
  have ub (t : ℝ) (ht : |t| ≤ k) : (|t| + |N y c-N x b|) / N x b ≤ 3/b*k := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by linarith [abs_nonneg t]) (by linarith) hb h₃
  exact ⟨(quotient_change h₁ h₂ (nx_le y c)).trans (ub _ hx),
    (quotient_change h₁ h₂ (ny_le y c)).trans (ub _ hu)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.quotient_change
#print axioms Manuscript.Details.normals_change

