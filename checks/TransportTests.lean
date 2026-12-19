import checks.RatioChain

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


local notation "Xₛ" => transported r x (scaledX a r f)
local notation "πₛ" => transported r x (scaledPi a D r x f g)
local notation "gₛ" => massRatio a D r x f g
local notation "Fₛ" => infiniteTest a r x
local notation "Iₛ" => Istar a D r (Fₛ) f g
local notation "Jₛ" => J a D r (Fₛ) f g
local notation "Yₛ" => bar a r x f (broad δ)
local notation "Rₛ" => ratio a D r x f g (fun y => broad δ y ^ dual a)
local notation "Mₛ" => (1/a)^a * ∫ v, ENNReal.toReal (Measure.rnDeriv (πₛ) (Xₛ) v) ^ a ∂Xₛ

lemma transported_bar (S : Scene f g) (hr : 0 < r) (a x) (hv : Measurable V) :
    (∫ v, V v ∂transported r x (scaledX a r f)) = bar a r x f V := by
  rw [transported_integral (scaledX_meas S a r)
    (Eventually.of_forall (scaledX_nn S hr a)) hv]
  apply integral_congr_ae
  filter_upwards with y
  rw [scaledX,zoom]
  ring

lemma transported_ratio (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hD : 0 < D) (x) (hv : Measurable V) :
    (∫ v, V v ∂transported r x (scaledPi a D r x f g)) = ratio a D r x f g V := by
  have ht := infinite_data ha hr x
  have hm : Measurable (scaledPi a D r x f g) :=
    (((S.high.meas.sub S.low.meas).mul ht.meas).div_const D)
  have hn : ∀ᵐ y, 0 ≤ scaledPi a D r x f g y :=
    (excess_nn S ht).mono fun _ hy => div_nonneg hy hD.le
  rw [transported_integral hm hn hv,ratio,PiD,← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  rw [scaledPi,div_mul_eq_mul_div]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.transported_bar
#print axioms StableHeat.Growth.Sampling.transported_ratio

