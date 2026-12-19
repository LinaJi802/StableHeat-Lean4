import StableHeat.Dues.Integral

/-! A logarithmic cost bound on the recent interval, including the exponent of the probe. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}


lemma cut_le (hn : 0 < n) (ht : t < T) : cutTime n T t ≤ t := by
  unfold cutTime
  linarith only [le_mul_of_one_le_right (sub_nonneg.mpr ht.le)
    (one_le_exp_iff.mpr (tick_pos hn).le)]

namespace Pilot
variable (U : Pilot a C n)
include U

lemma cap_power (ht : 0 < t) :
    t*startCap a n t ^ (a-1) ≤ 2 * exp (1000*tick n*(a-1)) := by
  have hh := demand_pos a n ht
  rw [startCap,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hh.le,demand,mul_comm (exp _),
    factor_power U.ha.1 ht (exp_pos _).le,← exp_mul,mul_left_comm,mul_div_cancel₀ _ ht.ne']
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith [U.ha.2] : a-1 ≤ 1)).trans_eq (rpow_one _)

lemma recent_ratio (ht : t < T) :
    ((startCap a n (T-t))^(1-a)+(a-1)*(t-cutTime n T t)) /
      ((startCap a n (T-t))^(1-a)+(a-1)*(t-t)) ≤
      exp ((1000*(a-1)+2)*tick n) := by
  have hp := sub_pos.mpr ht
  have hc := startCap_pos a n hp
  have hd := sub_nonneg.mpr (cut_le U.pos ht)
  rw [sub_self,mul_zero,add_zero,add_div,div_self (rpow_pos_of_pos hc _).ne',div_eq_mul_inv,
    ← rpow_neg hc.le,neg_sub]
  have hu : (a-1)*(t-cutTime n T t) ≤ exp (tick n)*(T-t) := by
    refine (mul_le_of_le_one_left hd (by linarith [U.ha.2])).trans ?_
    rw [mul_comm (exp _),cutTime]
    linarith
  have hv : (a-1)*(t-cutTime n T t)*startCap a n (T-t)^(a-1) ≤
      exp (tick n)*(2*exp (1000*tick n*(a-1))) := (mul_le_mul_of_nonneg_right hu (rpow_nonneg hc.le (a-1))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (U.cap_power hp) (exp_pos (tick n)).le)
  let b := tick n+1000*tick n*(a-1)
  have hb : 1 ≤ exp b := one_le_exp_iff.mpr
    (add_nonneg U.tickPositive.le (mul_nonneg (by have := U.tickPositive; positivity)
      (sub_nonneg.mpr U.ha.1.le)))
  rw [mul_left_comm (exp _),← exp_add] at hv
  rw [show (1000*(a-1)+2)*tick n = tick n+b by unfold b; ring,exp_add]
  linarith only [hv,hb,mul_le_mul_of_nonneg_right U.big (exp_pos b).le]

lemma recent_bound (ht : t < T) :
    Budget (volume.restrict (Ioc (cutTime n T t) t)) (Growth.recent a n T t) (1003*tick n) := by
  have hp := sub_pos.mpr ht
  have hd := sub_pos.mpr U.ha.1
  have hc := startCap_pos a n hp
  have he := cut_le U.pos ht
  have hh := constantV_arg U.ha.1 hc (sub_nonneg.mpr he)
  have hk := constantV_arg U.ha.1 hc (sub_nonneg.mpr (le_refl t))
  refine (reciprocal_blame hd he hk).bigger ?_
  apply (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (div_pos hh hk)).mpr
    (U.recent_ratio ht)) (one_div_pos.mpr hd).le).trans
  change p a*((1000*(a-1)+2)*tick n) ≤ _
  linarith only [congrArg (fun z => z*tick n) (p_mul U.ha.1),
    mul_le_mul_of_nonneg_right (small_p U.hl) U.tickPositive.le,U.tickPositive]

end Pilot
end StableHeat.Growth
