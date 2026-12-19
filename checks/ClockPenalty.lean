import checks.BackwardClock

/-! The integrating factor and the endpoint bound in (4.16).
The manuscript writes a for the likelihood coefficient 8/9.
We reserve a for α, and use exponent = p * (8/9). -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def exponent (a : ℝ) := p a * (8/9)
def survival (a C b t : ℝ) :=
  exp (-(∫ v in Ioc 0 t, lossRate a C b v))
def primitive (a C b t : ℝ) := exponent a * log (denom a C b t)

lemma exp_range (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) :
    exponent a ∈ Ioo (1/2:ℝ) 1 := by
  unfold exponent
  constructor <;> linarith [one_lt_p ha]

lemma primitive_deriv (hc : 0 < C) (hb : 0 < b) (ht : 0 ≤ t) (a) :
    HasDerivAt (primitive a C b) (lossRate a C b t) t := by
  have he := (((Real.hasDerivAt_exp t).sub_const 1).const_mul (C*b^(1/p a))).const_add 1
  have hd := zero_lt_one.trans_le (denom_ge hc hb ht a)
  refine ((he.log hd.ne').const_mul (exponent a)).congr_deriv ?_
  unfold lossRate ceilingRate denom exponent
  ring

lemma loss_cont (hc : 0 < C) (hb : 0 < b) (a) :
    ContinuousOn (lossRate a C b) (Ici 0) := by
  have hn (t) (ht : t ∈ Ici (0:ℝ)) : denom a C b t ≠ 0 :=
    (zero_lt_one.trans_le (denom_ge hc hb ht a)).ne'
  have hm : ContinuousOn (fun t => p a*C*b^(1/p a)*exp t) (Ici 0) := by fun_prop
  have hd : ContinuousOn (denom a C b) (Ici 0) := by unfold denom;fun_prop
  exact continuousOn_const.mul (hm.div hd hn)

theorem survival_eq (hc : 0 < C) (hb : 0 < b) (ht : 0 ≤ t) (a) :
    survival a C b t = denom a C b t ^ (-exponent a) := by
  have hi : ContinuousOn (lossRate a C b) (Icc 0 t) := (loss_cont hc hb a).mono (fun _ h => h.1)
  have hF : ContinuousOn (primitive a C b) (Icc 0 t) := fun _ hu =>
    (primitive_deriv hc hb hu.1 a).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF
    (fun v hv => primitive_deriv hc hb hv.1.le a) (hi.intervalIntegrable_of_Icc ht)
  rw [survival,← intervalIntegral.integral_of_le ht,he,
    show primitive a C b 0 = 0 by simp [primitive,denom],sub_zero,
    primitive,rpow_def_of_pos (zero_lt_one.trans_le (denom_ge hc hb ht a))]
  ring_nf

lemma period_pos (hd : 0 < δ) (hl : 1 ≤ log b) : 0 < period δ b := by
  have ht := zero_lt_one.trans_le hl
  exact log_pos (lt_add_of_pos_right _ (by unfold spreadTime; positivity))

lemma period_value (hd : 0 < δ) (hl : 1 ≤ log b) (a C) :
    denom a C b (period δ b) = 1+C*b^(1/p a)*(spreadTime δ⁻¹ * log b) := by
  have ht := zero_lt_one.trans_le hl
  rw [denom,period,exp_log (by unfold spreadTime; positivity),add_sub_cancel_left]

lemma price_power (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) :
    (b^(1/p a))^(-exponent a) = b^(-(8/9:ℝ)) := by
  rw [← rpow_mul hb.le,exponent]
  have hp := zero_lt_one.trans (one_lt_p ha)
  congr 1
  field_simp

theorem survival_lower (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ)
    (hc : 0 < C) (hb : 0 < b) (hl : 1 ≤ log b) :
    (1+C*spreadTime δ⁻¹)^(-exponent a) * b^(-(8/9:ℝ)) * (log b)^(-exponent a) ≤
      survival a C b (period δ b) := by
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hu := zero_lt_one.trans_le hl
  have hk : 0 < spreadTime δ⁻¹ := by unfold spreadTime; positivity
  have hj : 1 ≤ b := by rw [← Real.log_nonneg_iff hb];exact hu.le
  have ht := one_le_mul_of_one_le_of_one_le (one_le_rpow hj
    (show 0 ≤ 1/p a by positivity)) hl
  rw [survival_eq hc hb (period_pos hd hl).le,period_value hd hl,← price_power ha hb,
    ← mul_rpow (by positivity) (by positivity),← mul_rpow (by positivity) hu.le]
  apply rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr (by unfold exponent; positivity))
  linarith only [ht]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.survival_eq
#print axioms StableHeat.Growth.Sampling.survival_lower
