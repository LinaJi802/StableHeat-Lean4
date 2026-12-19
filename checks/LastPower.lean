import checks.FullWindowCost

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


/-- The expression on the right of the last inequality in Step 5
(the letter 'a' used for 8/9 there is written out here). -/
def lastPower (a δ b : ℝ) :=
  b^((1-8*δ)/p a - 8/9) * (log b)^(-(1/p a) - p a*(8/9))

lemma last_power_eq (hb : 1 < b) (a δ : ℝ) :
    lastPower a δ b = costScale a δ b * smallFactor a b := by
  rw [lastPower,costScale,smallFactor,mul_mul_mul_comm,
    ← rpow_add (zero_lt_one.trans hb),← rpow_add (log_pos hb),exponent]
  simp only [sub_eq_add_neg]

theorem last_bound (ha : a ∈ Ioo (1:ℝ) 2) (hb : 1 < b)
    (hl : c * smallFactor a b ≤ y)
    (hu : costConstant a * costScale a δ b * y ≤ 20) :
    (costConstant a * c) * lastPower a δ b ≤ 20 := by
  rw [last_power_eq hb]
  have h := mul_le_mul_of_nonneg_left hl (mul_pos (cost_pos ha) (costScale_pos hb a δ)).le
  exact (le_of_eq (by ring)).trans (h.trans hu)

theorem last_diverges (hd : 8/9 < (1-8*δ)/p a) (hc : 0 < c) :
    Tendsto (fun b => c * lastPower a δ b) atTop atTop := by
  have hh := (cost_diverges hd).const_mul_atTop hc
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
  rw [last_power_eq hb]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.lastPower
#print axioms StableHeat.Growth.Sampling.last_power_eq
#print axioms StableHeat.Growth.Sampling.last_bound
#print axioms StableHeat.Growth.Sampling.last_diverges

