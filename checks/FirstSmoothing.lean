import checks.FirstRate
import checks.ForwardDeficit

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
lemma deficit_range (ha : a ∈ Ioo (1:ℝ) 2) (t x) :
    deficit a t x ≤ ⨆ y, |deficit a t y| := by
  obtain ⟨C,hC,h⟩ := explicit_profile_upper ha (d:=1/4) (by constructor <;> norm_num)
  refine (le_abs_self _).trans (le_ciSup ⟨C,?_⟩ x)
  rintro _ ⟨y,rfl⟩
  dsimp only
  rw [abs_of_nonneg (deficit_nonneg ha t y)]
  exact ((sub_le_self _ (step_range ha t y).1).trans (h y)).trans
    (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))

theorem unit_decay (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ B > 0, ∀ t ≥ 0, ∀ x, deficit a (t+1) x ≤ B * exp (-decayRate a*t/2) := by
  obtain ⟨B,hB,h⟩ := L1_half_rate ha
  obtain ⟨C,hC,h'⟩ := one_unit_bound ha
  refine ⟨C*B,by positivity,fun t ht x => ?_⟩
  rw [mul_assoc]
  exact ((deficit_range ha _ x).trans (h' t)).trans
    (mul_le_mul_of_nonneg_left (h t ht) hC.le)

theorem unit_error (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ B > 0, ∀ t ≥ 0, maximumError a (t+1) ≤ B * exp (-errorRate a*t/2) := by
  obtain ⟨B,hB,h⟩ := unit_decay ha
  refine ⟨B^(a-1),Real.rpow_pos_of_pos hB _,fun t ht => (max_upper ha (h t ht)).trans_eq ?_⟩
  rw [Real.mul_rpow hB.le (exp_pos _).le,← exp_mul,errorRate]
  ring_nf

theorem all_error (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ B > 0, ∀ t ≥ 0, maximumError a t ≤ B * exp (-(errorRate a/2)*t) := by
  obtain ⟨C,hC,h⟩ := unit_error ha
  let M := max C (maximumError a 0)
  have hM : 0 < M := hC.trans_le (le_max_left _ _)
  refine ⟨M*exp (errorRate a/2),by positivity,fun t ht => ?_⟩
  rw [mul_assoc,← exp_add]
  rcases le_total t 1 with ht'|ht'
  · refine ((max_change ha ht).1.trans (le_max_right C _)).trans ?_
    exact le_mul_of_one_le_right hM.le (one_le_exp_iff.mpr
      (by nlinarith only [mul_nonneg (error_pos ha).le (sub_nonneg.mpr ht')]))
  have hh := h (t-1) (sub_nonneg.mpr ht')
  rw [sub_add_cancel] at hh
  refine hh.trans (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr ?_) (exp_pos _).le hM.le)
  linarith only

end Projection

end Manuscript

#print axioms Manuscript.Projection.deficit_range
#print axioms Manuscript.Projection.unit_decay
#print axioms Manuscript.Projection.unit_error
#print axioms Manuscript.Projection.all_error

