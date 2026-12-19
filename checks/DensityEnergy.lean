import checks.RootSlope

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Lower bound for I_* by the integral of the α-th power of the
Radon--Nikodym derivative against the rescaled upper solution. -/

def piCost (a D r x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  (1/a*massRatio a D r x f g (coord r x y))^a * scaledX a r f y

lemma massRatio_nn (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D) (x) :
    ∀ᵐ y, 0 ≤ massRatio a D r x f g (coord r x y) := by
  filter_upwards [S.order] with y hy
  unfold massRatio
  dsimp only
  rw [coord_inv hr]
  exact mul_nonneg (div_nonneg ((spectral.1 a ha).positive _).le hD.le)
    (div_nonneg (sub_nonneg.mpr hy) (S.high.nn y))

lemma charge_budget (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D) (x) :
    Budget volume (piCost a D r x f g) (Istar a D r (infiniteTest a r x) f g) := by
  have hv := infinite_data ha hr x
  have hp := zero_lt_one.trans ha.1
  have hb : Budget volume (star a D (infiniteTest a r x) f g)
      (∫ y, star a D (infiniteTest a r x) f g y) :=
    ⟨S.order.mono fun y hy =>
        rpow_nonneg (div_nonneg (offset_nn hp (S.low.nn y) hy (hv.nn y)) hD.le) _,
      star_int S ha hv hD,le_rfl⟩
  refine (hb.scale hr.le).mono ?_ ?_ ?_
  · have hm := (ratio_meas S ha D r x).comp (coord_meas r x)
    exact ((measurable_const.mul hm).pow_const a).mul (scaledX_meas S a r)
  · filter_upwards [massRatio_nn S ha hr hD x] with y hy
    exact mul_nonneg (rpow_nonneg (mul_nonneg (by positivity) hy) a) (scaledX_nn S hr a y)
  · filter_upwards [S.order] with y hy
    exact charge_point ha hr hD (S.low.nn y) hy x

theorem density_energy (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D) (x) :
    let X := transported r x (scaledX a r f)
    (1/a)^a * (∫ v, massRatio a D r x f g v ^ a ∂X) ≤
      Istar a D r (infiniteTest a r x) f g := by
  dsimp only
  rw [transported_integral (scaledX_meas S a r) (ae_of_all _ (scaledX_nn S hr a))
      ((ratio_meas S ha D r x).pow_const a),← integral_const_mul]
  refine le_trans (le_of_eq ?_) (charge_budget S ha hr hD x).le
  refine integral_congr_ae ?_
  filter_upwards [massRatio_nn S ha hr hD x] with y hy
  have hp := zero_lt_one.trans ha.1
  rw [piCost,mul_rpow (by positivity) hy]
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.charge_budget
#print axioms StableHeat.Growth.Sampling.density_energy

