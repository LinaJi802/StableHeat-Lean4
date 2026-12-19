import checks.FinalSmoothing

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
lemma choose_lag (hd : d < 1/2) : ∃ A > 0, d ≤ exp A/(2*(exp A+1)) := by
  obtain ⟨A,hA,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tendsto_exp_atTop.eventually (eventually_ge_atTop (2*d/(1-2*d))))).exists
  have h' := (div_le_iff₀ (by linarith : 0 < 1-2*d)).mp h
  refine ⟨A,hA,(le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith only [h']

lemma terminal_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : d < 1/2) :
    ∃ A > 0, ∃ C > 0, ∀ t ≥ A, ∀ x : ℝ,
      deficit a t x ≤ C * exp (-decayRate a*t) * exp (-d*x^2) := by
  obtain ⟨A,hA,h⟩ := choose_lag hd
  obtain ⟨C,hC,h'⟩ := lag_decay ha hA
  refine ⟨A,hA,C,hC,fun t ht x => (h' t ht x).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))⟩
  rw [← div_mul_eq_mul_div,neg_div]
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg x)

lemma early_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : d < 1/2) (A : ℝ) :
    ∃ B > 0, ∀ t ≤ A, ∀ x : ℝ,
      deficit a t x ≤ B * exp (-decayRate a*t) * exp (-d*x^2) := by
  obtain ⟨C,hC,h⟩ := explicit_profile_upper ha (d:=max d (1/4))
    ⟨lt_max_of_lt_right (by norm_num),max_lt hd (by norm_num)⟩
  refine ⟨C * exp (decayRate a * A),by positivity,fun t ht x => ?_⟩
  apply ((sub_le_self _ (step_range ha t x).1).trans (h x)).trans
  rw [mul_assoc C (exp _),← exp_add]
  have he : 0 ≤ decayRate a*A + -decayRate a*t := by
    linarith only [mul_le_mul_of_nonneg_left ht (decay_pos ha).le]
  exact mul_le_mul (le_mul_of_one_le_right hC.le (one_le_exp_iff.mpr he))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (sq_nonneg _)))
    (exp_pos _).le (by positivity)

theorem gaussian_decay (ha : a ∈ Ioo (1:ℝ) 2) (hd : d < 1/2) :
    ∃ C > 0, ∀ t x, deficit a t x ≤ C * exp (-decayRate a*t) * exp (-d*x^2) := by
  obtain ⟨A,_,C,hC,h⟩ := terminal_bound ha hd
  obtain ⟨B,hB,h'⟩ := early_bound ha hd A
  refine ⟨max C B,lt_max_of_lt_left hC,fun t x => ?_⟩
  rcases le_total A t with ht|ht
  · exact (h t ht x).trans (by gcongr;exact le_max_left _ _)
  exact (h' t ht x).trans (by gcongr;exact le_max_right _ _)

end Projection

end Manuscript

#print axioms Manuscript.Projection.choose_lag
#print axioms Manuscript.Projection.terminal_bound
#print axioms Manuscript.Projection.early_bound
#print axioms Manuscript.Projection.gaussian_decay

