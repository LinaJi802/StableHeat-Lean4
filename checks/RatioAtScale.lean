import checks.ExactEnergy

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

theorem rn_real (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (Fₛ) f g) (hD : 0 < D) :
    ∀ᵐ v ∂Xₛ, ((πₛ).rnDeriv (Xₛ) v).toReal = gₛ v := by
  have hm : ∀ᵐ v ∂Xₛ, 0 ≤ gₛ v := by
    refine (ae_map_iff (coord_meas r x).aemeasurable
      (measurableSet_le measurable_const (ratio_meas S ha D r x))).mpr ?_
    exact (withDensity_absolutelyContinuous _ _).ae_le (massRatio_nn S ha hr hD x)
  filter_upwards [(relative_mass S ha hr he hD).2.2.2,hm] with v hv hh
  rw [hv,ENNReal.toReal_ofReal hh]

theorem rn_energy (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (Fₛ) f g) (hD : 0 < D) :
    Mₛ = (1/a)^a * ∫ v, gₛ v ^ a ∂Xₛ := by
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [rn_real S ha hr he hD] with v hv
  rw [hv]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.rn_real
#print axioms StableHeat.Growth.Sampling.rn_energy

