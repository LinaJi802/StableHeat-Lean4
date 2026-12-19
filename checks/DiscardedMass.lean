import checks.DivergingCost

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The two losses in the passage to Bᵤ. The bound e^{M+C K_b}
is smaller than b^ε for each fixed ε>0. -/

def tails (a M C b : ℝ) := exp (M+C*price a b)/b + (b^2)⁻¹

theorem subpower (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (M C : ℝ) (he : 0 < ε) :
    ∀ᶠ b in atTop, exp (M+C*price a b) ≤ b^ε := by
  have h := (tendsto_log_atTop.const_div_atTop M).add ((price_growth ha hp).2.const_mul C)
  rw [mul_zero,zero_add] at h
  filter_upwards [eventually_gt_atTop (1:ℝ), h.eventually (gt_mem_nhds he)] with b hb h₁
  rw [rpow_def_of_pos (zero_lt_one.trans hb),exp_le_exp,mul_comm (log b) ε]
  have hh : (M+C*price a b)/log b < ε := by
    rw [add_div,mul_div_assoc C]
    exact h₁
  exact ((div_lt_iff₀ (log_pos hb)).mp hh).le

lemma tails_power (hb : 1 < b) {M : ℝ} (h : exp (M+C*price a b) ≤ b^((1:ℝ)/18)) :
    tails a M C b ≤ 2*b^(-(17/18:ℝ)) := by
  have hp := zero_lt_one.trans hb
  have h₁ := div_le_div_of_nonneg_right h hp.le
  rw [show b^((1:ℝ)/18)/b = b^(-(17/18:ℝ)) by
    rw [show -(17/18:ℝ) = 1/18 - 1 by norm_num,rpow_sub hp,rpow_one]] at h₁
  have h₂ := rpow_le_rpow_of_exponent_le hb.le (by norm_num : -(2:ℝ) ≤ -(17/18:ℝ))
  rw [rpow_neg hp.le,rpow_two] at h₂
  unfold tails
  linarith only [h₁,h₂]

lemma split_scale (hb : 1 < b) (a) :
    smallFactor a b = b^(-(17/18:ℝ)) * (b^((1:ℝ)/18)*(log b)^(-exponent a)) := by
  rw [← mul_assoc,← rpow_add (zero_lt_one.trans hb),smallFactor]
  norm_num

theorem tails_small (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (M C : ℝ) (he : 0 < ε) :
    ∀ᶠ b in atTop, tails a M C b ≤ ε * smallFactor a b := by
  filter_upwards [eventually_gt_atTop (1:ℝ),subpower ha hp M C (by norm_num : (0:ℝ) < 1/18),
    (power_diverges (by norm_num : (0:ℝ) < 1/18) (exponent a)).eventually
      (eventually_ge_atTop (2/ε))] with b hb h₁ h₂
  have hp' := zero_lt_one.trans hb
  refine (tails_power hb h₁).trans ?_
  rw [split_scale hb,mul_comm ε,mul_assoc,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp h₂) (rpow_nonneg hp'.le _)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.subpower
#print axioms StableHeat.Growth.Sampling.tails_power
#print axioms StableHeat.Growth.Sampling.tails_small

