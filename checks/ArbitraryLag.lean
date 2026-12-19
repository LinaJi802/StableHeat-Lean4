import checks.SecondRate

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
lemma lag_pos (hA : 0 < A) : 0 < exp A-1 := sub_pos.mpr (one_lt_exp_iff.mpr hA)

theorem step_lag (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A) (t x) :
    stepU a (t+A) x =
      exp (A*p a) * functionV a (stepU a t) (exp A-1) (√(exp A)*x) := by
  have he := sqrt_pos_of_pos (exp_pos A)
  rw [stepU,stepU,add_mul,exp_add,
    point_flow ha (exp_pos _).le zero_lt_one (lag_pos hA),sub_add_cancel,
    point_scaling ha (exp_pos _).le (exp_pos _),mul_div_cancel_left₀ _ he.ne',
    ← exp_mul,← exp_mul,mul_neg,exp_neg,← mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',one_mul]

lemma profile_pos (ha : a ∈ Ioo (1:ℝ) 2) (x) : 0 ≤ StableHeat.F a x :=
  (step_range ha 0 x).1.trans (step_range ha 0 x).2

lemma profile_bb (ha : a ∈ Ioo (1:ℝ) 2) : BB (StableHeat.F a) := by
  rw [F_eq ha]
  let P := Shooting.canonical a ha
  exact BB.of_nonneg P.C2.continuous.measurable (fun x => (P.pos x).le)
    (P.le_center (Shooting.canonical_even ha))

lemma step_bb (ha : a ∈ Ioo (1:ℝ) 2) (t) : BB (stepU a t) :=
  (pointV_data ha (exp_pos _).le zero_lt_one).toBB

theorem profile_comparison (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) (s x) :
    0 ≤ functionV a (StableHeat.F a) t x - functionV a (stepU a s) t x ∧
    functionV a (StableHeat.F a) t x - functionV a (stepU a s) t x ≤ P t (deficit a s) x := by
  have hf := profile_bb ha
  have hg := step_bb ha s
  have hn := profile_pos ha
  have hm := fun y => (step_range ha s y).1
  have h := function_comparison ha hg hf hm hn ht x
  have h' := function_comparison ha hf hg hn hm ht x
  simp_rw [max_eq_right (sub_nonpos.mpr (step_range ha s _).2),P_const] at h
  simp_rw [max_eq_left (sub_nonneg.mpr (step_range ha s _).2)] at h'
  exact ⟨sub_nonneg.mpr (sub_nonpos.mp ((le_max_left _ _).trans h)),
    (le_max_left _ _).trans h'⟩

end Projection

end Manuscript

#print axioms Manuscript.Projection.lag_pos
#print axioms Manuscript.Projection.step_lag
#print axioms Manuscript.Projection.profile_pos
#print axioms Manuscript.Projection.profile_bb
#print axioms Manuscript.Projection.step_bb
#print axioms Manuscript.Projection.profile_comparison

