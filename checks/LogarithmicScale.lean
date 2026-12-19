import checks.FixedWindowLimit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The two strict separations of powers of log b. Both use p·(8/9)<1. -/

def smallFactor (a b : ℝ) := b^(-(8/9:ℝ)) * (log b)^(-exponent a)

lemma smallFactor_pos (hb : 1 < b) (a) : 0 < smallFactor a b := by
  have hh := zero_lt_one.trans hb
  have ht := log_pos hb
  unfold smallFactor
  positivity

lemma power_gap (hx : x < y) :
    Tendsto (fun b => (log b)^x/(log b)^y) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hx)).comp tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
  rw [Function.comp_apply,neg_sub,rpow_sub (log_pos hb)]

theorem price_growth (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) :
    Tendsto (fun b => (log b)^(exponent a)/price a b) atTop (𝓝 0) ∧
    Tendsto (fun b => price a b/log b) atTop (𝓝 0) := by
  have he := (exp_range ha hp).2
  refine ⟨power_gap (by linarith : exponent a < (1+exponent a)/2),?_⟩
  simpa only [price,rpow_one] using power_gap (by linarith : (1+exponent a)/2 < 1)

lemma cost_identity (hb : 1 < b) (a K : ℝ) :
    20*(K*b^(-(8/9:ℝ)))/price a b =
      (20*K*((log b)^(exponent a)/price a b))*smallFactor a b := by
  have h := log_pos hb
  have hi := rpow_pos_of_pos h (exponent a)
  rw [smallFactor,rpow_neg h.le]
  have hp := price_pos hb a
  field_simp

lemma price_small (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ b in atTop, 20*(K*b^(-(8/9:ℝ)))/price a b ≤ c*smallFactor a b := by
  have hv := (price_growth ha hp).1.const_mul (20*K)
  rw [mul_zero] at hv
  filter_upwards [eventually_gt_atTop (1:ℝ),hv.eventually (gt_mem_nhds hc)] with b hb ht
  rw [cost_identity hb]
  exact mul_le_mul_of_nonneg_right (le_of_lt ht) (smallFactor_pos hb a).le

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.power_gap
#print axioms StableHeat.Growth.Sampling.price_growth
#print axioms StableHeat.Growth.Sampling.price_small

