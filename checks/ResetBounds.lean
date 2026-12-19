import checks.RebasedEvolution

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
variable (H : Input a L f)
include H

lemma Input.Y_start (hs : 0 < s) : ∃ g, RegularStart (Y a L f s) g := by
  rw [restart_mild H.ha H.raw H.mild (half_pos hs) (half_lt_self hs)]
  exact regular_start ⟨H.bb (half_pos hs),H.nn (half_pos hs)⟩ H.ha
    (sub_pos.mpr (half_lt_self hs))

lemma Input.resetY (hs : 0 < s) :
    resetTime s (Y a L f) = functionV a (Y a L f s) := by
  funext t
  rcases le_or_gt t 0 with ht|ht
  · rw [resetTime,max_eq_right ht,zero_add,functionV_nonpos ht]
  rw [resetTime,max_eq_left ht.le,
    restart_mild H.ha H.raw H.mild hs (lt_add_of_pos_left s ht),add_sub_cancel_right]

lemma Input.resetY_field (hs : 0 < s) : Field (resetTime s (Y a L f)) := by
  obtain ⟨g,h⟩ := H.Y_start hs
  rw [H.resetY hs]
  exact h.sol_field H.ha

lemma Input.resetB_field (hL : 0 < L) (hs : 0 < s) : Field (resetTime s (B a L f)) := by
  have hz := Form.Z_pos
  refine field_of_bounded (resetTime_cont hs (fun _ ht => H.B_cont hL ht))
    ⟨Form.Z/√s,by positivity,fun t x => ?_⟩
  have he : s ≤ max t 0+s := le_add_of_nonneg_left (le_max_right t 0)
  have hp := hs.trans_le he
  rw [resetTime,abs_of_pos (H.B_pos hp x)]
  exact (H.B_bounds hp x).2.trans ((K_bound hp x).trans
    (div_le_div_of_nonneg_left hz.le (sqrt_pos_of_pos hs) (sqrt_le_sqrt he)))

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.Y_start
#print axioms StableHeat.Mix.Input.resetY_field
#print axioms StableHeat.Mix.Input.resetB_field

