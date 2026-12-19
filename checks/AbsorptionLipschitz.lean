import checks.ScaledComparison

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}

/-- Translation and comparison preserve the initial spatial Lipschitz constant. -/
theorem solution_lipschitz (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    {L : ℝ≥0} (hl : LipschitzWith L f) (t : ℝ) :
    LipschitzWith L (functionV a f t) := by
  rw [lipschitzWith_iff_dist_le_mul] at hl ⊢
  intro x y
  have he := (hf.translation (x-y)).distance hf ha t y
  rw [hf.translate ha,sub_add_cancel] at he
  rw [Real.dist_eq,Real.dist_eq]
  apply he.trans
  apply le_trans (le_abs_self _)
  apply Heat.P_bound
  intro z
  have h := hl (x-y+z) z
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_right] at h
  rwa [abs_abs]

theorem solution_derivative_bound (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    {L : ℝ≥0} (hl : LipschitzWith L f) (t x) :
    |deriv (functionV a f t) x| ≤ (L:ℝ) := by
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitz (solution_lipschitz ha hf hl _)

end Details

end Manuscript

#print axioms Manuscript.Details.solution_lipschitz
#print axioms Manuscript.Details.solution_derivative_bound

