import checks.MassEnergy

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

def unitFactor (a d : ℝ) :=
  max 1 (tailFactor d / √(exp 1 - 1)) * (exp 1)^(Lambda a+1/2)

lemma unitFactor_pos (a d) : 0 < unitFactor a d :=
  mul_pos (lt_max_of_lt_left zero_lt_one) (rpow_pos_of_pos (exp_pos _) _)

theorem Killed.last_unit (U : Killed a 1 u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hw : Width d D u) (hs : 1 ≤ s) (x) :
    u (exp 1 * s) x * s^(Lambda a+1/2) ≤ tailFactor d / √(exp 1-1) * D := by
  have hp := zero_lt_one.trans_le hs
  have he := Real.one_lt_exp_iff.mpr zero_lt_one
  have hh := sqrt_pos_of_pos (sub_pos.mpr he)
  have h := U.toSubheat.smooth_energy hw hs (lt_mul_of_one_lt_left hp he) x
  have hz := Form.Z_pos
  have h' := h.trans (mul_le_mul_of_nonneg_left (U.norm_decay ha hw hs) (by positivity))
  refine (mul_le_mul_of_nonneg_right h' (rpow_nonneg hp.le _)).trans ?_
  refine le_trans (b := Form.Z * √(energy u 1) / √(exp 1-1)) ?_ ?_
  · rw [show exp 1 * s - s = (exp 1-1)*s by ring,Real.sqrt_mul (sub_nonneg.mpr he.le),
      sqrt_eq_rpow s,rpow_neg hp.le,rpow_add hp]
    have hl := rpow_pos_of_pos hp (Lambda a)
    have hk := rpow_pos_of_pos hp (1/2:ℝ)
    exact le_of_eq (by field_simp)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (U.toSubheat.initial_norm hw) hh.le

theorem Killed.late (U : Killed a 1 u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hw : Width d D u) (ht : exp 1 ≤ t) (x) :
    u t x * t^(Lambda a+1/2) ≤ unitFactor a d * D := by
  have hs : 1 ≤ t / exp 1 := (one_le_div (exp_pos _)).mpr ht
  have hp := zero_lt_one.trans_le hs
  have h := U.last_unit ha hw hs x
  rw [mul_div_cancel₀ _ (exp_pos _).ne'] at h
  unfold unitFactor
  rw [mul_right_comm _ _ D]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.nonneg))
    (rpow_nonneg (exp_pos _).le _))
  rw [mul_assoc,← mul_rpow hp.le (exp_pos _).le,div_mul_cancel₀ _ (exp_pos _).ne']

theorem Subheat.early (U : Subheat 1 u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hw : Width d D u) (ht : 1 ≤ t) (he : t ≤ exp 1) (x) :
    u t x * t^(Lambda a+1/2) ≤ unitFactor a d * D := by
  have hb := (U.gaussian hw ht x).trans (mul_le_of_le_one_right hw.nonneg
    (Linear.E_le (by linarith [hw.range.1]) _))
  have hi := (rates ha).1
  unfold ρ at hi
  have hp : 0 ≤ Lambda a+1/2 := by linarith [one_lt_p ha]
  unfold unitFactor
  rw [mul_right_comm _ _ D]
  exact mul_le_mul (hb.trans (le_mul_of_one_le_left hw.nonneg (le_max_left _ _)))
    (rpow_le_rpow (zero_le_one.trans ht) he hp)
    (rpow_nonneg (zero_le_one.trans ht) _)
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hw.nonneg)

theorem Killed.uniform (U : Killed a 1 u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hw : Width d D u) (ht : 1 ≤ t) (x) :
    u t x ≤ unitFactor a d * D * t^(-(Lambda a+1/2)) := by
  have hp := zero_lt_one.trans_le ht
  rw [rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hp _)]
  rcases le_total t (exp 1) with h|h
  · exact U.toSubheat.early ha hw ht h x
  exact U.late ha hw h x

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.unitFactor
#print axioms Manuscript.LinearEstimate.unitFactor_pos
#print axioms Manuscript.LinearEstimate.Killed.last_unit
#print axioms Manuscript.LinearEstimate.Killed.late
#print axioms Manuscript.LinearEstimate.Subheat.early
#print axioms Manuscript.LinearEstimate.Killed.uniform

