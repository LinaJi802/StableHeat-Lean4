import checks.ShiftedLaplaceBound

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson SPDE.Dynkin
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

lemma coefficient_lower (ha : 1 < a) (hy : 0 ≤ y) (h : y ≤ x) :
    y ≤ x^(1-1/a)*y^(1/a) := by
  have hp := zero_lt_one.trans ha
  have he : y^(1-1/a)*y^(1/a) = y := by
    rcases hy.eq_or_lt with rfl|hy
    · rw [zero_rpow (one_div_ne_zero hp.ne'),mul_zero]
    rw [← rpow_add hy,sub_add_cancel,rpow_one]
  refine he.symm.trans_le ?_
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow hy h (sub_nonneg.mpr ((div_le_one hp).mpr ha.le))) (rpow_nonneg hy _)

/-- Even with a common cutoff the same noise mark can change only
the larger state. This holds for any strictly ordered densities. -/
theorem one_effective (ha : 0 < a) (hd : 0 < d) (hy : 0 ≤ y) (hx : y < x) :
    ∃ z > 0, 0 < J a d x z ∧ J a d y z = 0 := by
  have hr : root a y < root a x := rpow_lt_rpow hy hx (by positivity)
  let m := (root a x+root a y)/2
  have hm : 0 < m := lt_of_le_of_lt (root_nonneg a hy) (by unfold m; linarith only [hr])
  have hz := div_pos hd hm
  have he : m*(d/m) = d := by field_simp
  refine ⟨d/m,hz,(J_pos ..).mpr ?_,le_antisymm (le_of_not_gt ?_) (J_nn ..)⟩
  · exact he.symm.trans_lt (mul_lt_mul_of_pos_right (by unfold m; linarith only [hr]) hz)
  · intro h
    have h' := mul_lt_mul_of_pos_right (show root a y < m by unfold m; linarith only [hr]) hz
    exact ((J_pos ..).mp h).not_ge (h'.le.trans_eq he)

end Details

end Manuscript

#print axioms Manuscript.Details.coefficient_lower
#print axioms Manuscript.Details.one_effective

