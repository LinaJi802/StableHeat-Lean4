import checks.CostOnSmall

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Last limit of Step 5. The margin 1-p·(8/9) is strictly positive,
so a single δ works for the two successive limits. -/

lemma choose_delta (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) :
    ∃ δ ∈ Ioo (0:ℝ) (1/4), 8/9 < (1-8*δ)/p a := by
  obtain ⟨he,hh⟩ := exp_range ha hp
  refine ⟨(1-exponent a)/16,⟨by linarith,by linarith⟩,?_⟩
  rw [lt_div_iff₀ (zero_lt_one.trans (one_lt_p ha))]
  unfold exponent at *
  linarith

lemma power_diverges (hx : 0 < x) (y : ℝ) :
    Tendsto (fun b : ℝ => b^x * (log b)^(-y)) atTop atTop := by
  have hh : Tendsto (fun b : ℝ => (log b)^y / b^x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(isLittleO_log_rpow_rpow_atTop y hx).tendsto_div_nhds_zero,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
    have hp := zero_lt_one.trans hb
    have ht := log_pos hb
    show 0 < (log b)^y / b^x
    positivity
  refine (tendsto_inv_nhdsGT_zero.comp hh).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
  rw [Function.comp_apply,inv_div,rpow_neg (log_pos hb).le,div_eq_mul_inv]

theorem cost_diverges (hd : 8/9 < (1-8*δ)/p a) :
    Tendsto (fun b => costScale a δ b * smallFactor a b) atTop atTop := by
  refine (power_diverges (sub_pos.mpr hd) (1/p a + exponent a)).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
  rw [costScale,smallFactor,mul_mul_mul_comm,← rpow_add (zero_lt_one.trans hb),
    ← rpow_add (log_pos hb),sub_eq_add_neg,neg_add]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.choose_delta
#print axioms StableHeat.Growth.Sampling.power_diverges
#print axioms StableHeat.Growth.Sampling.cost_diverges

