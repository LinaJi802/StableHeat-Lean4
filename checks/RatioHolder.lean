import checks.DensityEnergy

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Hölder for the density ratio. The product form includes the case
where the tested mass is zero. -/

lemma power_reassembly (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (y^a * x)^(1/a) * (x*z)^(dual a) = x*y*z^(dual a) := by
  have hp := zero_lt_one.trans ha
  rcases hx.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_rpow (by positivity : 1/a ≠ 0),zero_mul,zero_mul,zero_mul]
  rw [mul_rpow (rpow_nonneg hy _) hx,mul_rpow hx hz,one_div,rpow_rpow_inv hy hp.ne',
    ← mul_assoc,mul_assoc y,← rpow_add h,show a⁻¹+dual a=1 by rw [dual,one_div];ring,mul_comm y]
  rw [rpow_one]

lemma mixed_identity (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D) (x)
    (hv : Data V) :
    (∫ y, piCost a D r x f g y ^ (1/a) * (f y * zoom a r x V y)^(dual a)) =
      1/a * ratio a D r x f g (fun y => V y ^ dual a) := by
  have hp := zero_lt_one.trans ha.1
  rw [ratio,PiD,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [massRatio_nn S ha hr hD x,scaled_identity S hr a D x] with y hy he
  have ht : f y * zoom a r x V y = scaledX a r f y * V (coord r x y) := by
    unfold zoom scaledX
    ring
  have hu : excess (infiniteTest a r x) f g y / D = _ := he
  rw [ht,piCost,power_reassembly ha.1 (scaledX_nn S hr a y) (mul_nonneg (by positivity) hy)
    (hv.nn _),mul_div_right_comm,hu]
  ring

theorem ratio_holder (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D) (x)
    (hv : Data V) :
    (1/a * ratio a D r x f g (fun y => V y ^ dual a))^a ≤
      Istar a D r (infiniteTest a r x) f g * (bar a r x f V)^(1/p a) := by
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
  exact mul_le_mul_of_nonneg_right ht.le (rpow_nonneg hk _)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.power_reassembly
#print axioms StableHeat.Growth.Sampling.mixed_identity
#print axioms StableHeat.Growth.Sampling.ratio_holder

