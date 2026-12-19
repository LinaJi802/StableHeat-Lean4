import checks.ScaledComparison
import StableHeat.Secant.Slopes

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}

/-- The killing rate with its diagonal value, lines 444–447. -/
def diffRate (a x y : ℝ) := if x = y then a*x^(a-1) else (x^a - y^a)/(x-y)

lemma diffRate_self (a x) : diffRate a x x = a*x^(a-1) := by simp [diffRate]

lemma diffRate_mul (a x y) : diffRate a x y * (x-y) = x^a - y^a := by
  by_cases h : x = y
  · simp [h]
  rw [diffRate,ite_eq_right h,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

lemma diffRate_swap (a x y) : diffRate a x y = diffRate a y x := by
  by_cases h : x = y
  · rw [h]
  rw [diffRate,diffRate,ite_eq_right h,ite_eq_right (Ne.symm h),← neg_sub (y^a),← neg_sub y,neg_div_neg_eq]

lemma diffRate_slope (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (hxy : x ≤ y) :
    diffRate a x y = Mix.slope a x y := by
  rcases hxy.eq_or_lt with e|h
  · rw [e,diffRate_self,Mix.slope_self]
  apply mul_right_cancel₀ (sub_ne_zero.mpr h.ne')
  rw [diffRate_swap,diffRate_mul,Mix.slope_id ha hx h.le]

lemma diffRate_bounded (ha : a ∈ Ioo (1:ℝ) 2) (hx : x ∈ Icc (0:ℝ) B)
    (hy : y ∈ Icc (0:ℝ) B) : diffRate a x y ∈ Icc (0:ℝ) (a*B^(a-1)) := by
  have hp := zero_lt_one.trans ha.1
  have hh (x y : ℝ) (hu : 0 ≤ x) (h : x ≤ y) (hv : y ≤ B) :
      diffRate a x y ∈ Icc (0:ℝ) (a*B^(a-1)) := by
    rw [diffRate_slope ha hu h]
    have hb := Mix.slope_bounds ha hu h
    exact ⟨(mul_nonneg hp.le (Real.rpow_nonneg hu _)).trans hb.1,hb.2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hu.trans h) hv
        (sub_nonneg.mpr ha.1.le)) hp.le)⟩
  rcases le_total x y with h|h
  · exact hh _ _ hx.1 h hy.2
  rw [diffRate_swap]
  exact hh _ _ hy.1 h hx.2

end Details

end Manuscript

#print axioms Manuscript.Details.diffRate_self
#print axioms Manuscript.Details.diffRate_mul
#print axioms Manuscript.Details.diffRate_swap
#print axioms Manuscript.Details.diffRate_slope
#print axioms Manuscript.Details.diffRate_bounded

