import StableHeat.Low.Retain

/-! The improved bound for outward jumps. The power of L is uniform
even when the signed average is close to a boundary of the cone. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set Filter Topology MeasureTheory SPDE Bands
variable (q : Tune) {a h x U z d : ℝ} {f g : ℝ → ℝ}

lemma outward (ha : a ∈ Ioo (1:ℝ) 2) (hu : 0 < U) (hd : U/2 ≤ |d|) (hz : 0 < d*z) :
    q.multiplier a d U z ≤ 8/q.L^2*U^(1-a) := by
  have he : U/2 ≤ reach d (q.σ U) z := by
    rw [reach,ite_eq_left hz]; exact hd.trans (le_add_of_nonneg_left (q.σ_nn hu.le))
  have hp := (half_pos hu).trans_le he
  have hl := q.L_pos
  have hv : q.σ U/reach d (q.σ U) z ≤ 2/q.L := by
    refine ((div_le_div_of_nonneg_right (q.σ_small hu.le) hp.le).trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos hu) he)).trans_eq ?_
    field_simp
  have ht : (U/2)^(1-a) ≤ 2*U^(1-a) := by
    rw [div_rpow hu.le (by norm_num),div_eq_inv_mul,← rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith [ha.2] : -(1-a) ≤ 1)).trans_eq (rpow_one _)) (by positivity)
  rw [multiplier,factor_eq _ _ hp]
  refine (mul_le_mul (pow_le_pow_left₀ (div_nonneg (q.σ_nn hu.le) hp.le) hv 2)
    ((rpow_le_rpow_of_nonpos (half_pos hu) he (sub_nonpos.mpr ha.1.le)).trans ht)
      (by positivity) (sq_nonneg _)).trans_eq ?_
  ring

lemma sign_bound (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (hu : A h x f g ≤ q.B) :
    q.S a h x f g ≤ q.R a h x f g +
      8/q.L^2 * (Both.cap a*heatPow a h) * low (2-a) q.B (A h x f g) := by
  have hp := A_nn hh hf.nn hg.nn x
  have ht := heatPow_pos a hh
  have hc := Both.cap_pos a
  rw [low_eq (sub_pos.mpr ha.2) hp hu]
  rcases hp.eq_or_lt with hz|hp
  · rw [q.S_zero ha.1 hh hf hg hz.symm]
    exact add_nonneg (q.R_nn _ hh hf hg _) (by rw [← hz]; positivity)
  have hw := (weight_budget ha.1 hh hf hg x).scale
    (by positivity : 0 ≤ 8/q.L^2 * A h x f g^(1-a))
  have hk := q.kept_budget ha.1 hh hf hg x
  rw [S,R,below,ite_eq_left hu]
  refine (integral_mono (q.scalar_bound ha.1 hh hf hg x).int (hk.int.add hw.int) ?_).trans ?_
  · intro y
    simp only [Pi.add_apply,kept]
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (weight_nn _ hh hf hg _ _))
    next hn =>
      rw [retain,not_or,not_lt,not_le] at hn
      rw [zero_add,mul_comm _ (weight _ _ _ _ _ _)]
      exact mul_le_mul (minus_le ha.1 hh hf hg _ _) (q.outward ha hp hn.1 hn.2)
        (q.multiplier_nn _ _ _ hp.le) (weight_nn _ hh hf hg _ _)
  · rw [integral_add' hk.int hw.int]
    apply add_le_add le_rfl
    refine hw.le.trans_eq ?_
    rw [show 2-a=1-a+1 by ring,rpow_add_one hp.ne']
    ring

end StableHeat.Jump.Tune
