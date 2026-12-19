import checks.RetentionByStopping
import checks.LowerByStopping

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem cost_as_ratio_energy (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D) (x) :
    let X := transported r x (scaledX a r f)
    (1/a)^a * (∫ v, massRatio a D r x f g v ^ a ∂X) =
      ∫ y, piCost a D r x f g y := by
  dsimp only
  rw [transported_integral (scaledX_meas S a r) (ae_of_all _ (scaledX_nn S hr a))
      ((ratio_meas S ha D r x).pow_const a),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [massRatio_nn S ha hr hD x] with y hy
  have hp := zero_lt_one.trans ha.1
  rw [piCost,mul_rpow (by positivity) hy]
  ring

theorem holder_density (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D) (x)
    (hv : Data V) :
    (1/a * ratio a D r x f g (fun y => V y ^ dual a))^a ≤
      ((1/a)^a * ∫ v, massRatio a D r x f g v ^ a ∂transported r x (scaledX a r f)) * (bar a r x f V)^(1/p a) := by
  rw [cost_as_ratio_energy S ha hr hD]
  have hp := zero_lt_one.trans ha.1
  have ht := charge_budget S ha hr hD x
  have hw := zoom_data hv hr a x
  have hf := S.high.integral hw.toBB
  have hu := ae_of_all volume fun y => mul_nonneg (S.high.nn y) (hw.nn y)
  obtain ⟨_,hh⟩ := mixed_powers ha.1 ht.int hf ht.nn hu
  have hj := integral_nonneg_of_ae ht.nn
  have hk : 0 ≤ bar a r x f V := integral_nonneg_of_ae hu
  have hn : 0 ≤ ∫ y, piCost a D r x f g y ^ (1/a) * (f y * zoom a r x V y)^(dual a) :=
    integral_nonneg_of_ae (ht.nn.mono fun y hy => mul_nonneg (rpow_nonneg hy _)
      (rpow_nonneg (mul_nonneg (S.high.nn y) (hw.nn y)) _))
  rw [← mixed_identity S ha hr hD x hv]
  refine (rpow_le_rpow hn hh hp.le).trans ?_
  change ((∫ y, piCost a D r x f g y)^(1/a)*(bar a r x f V)^(dual a))^a ≤ _
  rw [mul_rpow (rpow_nonneg hj _) (rpow_nonneg hk _),one_div a,rpow_inv_rpow hj hp.ne',
    ← rpow_mul hk,dual_mul ha.1,show 1/p a = a-1 by simp [p]]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.cost_as_ratio_energy
#print axioms StableHeat.Growth.Sampling.holder_density

