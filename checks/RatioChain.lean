import checks.PositiveBroad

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

def rnCost (a : ℝ) (ν X : Measure ℝ) :=
  (1/a)^a * ∫ v, (ν.rnDeriv X v).toReal ^ a ∂X

/-- Density, normalization, and the three successive bounds in Step 5. -/
structure DensityChain (a D r x δ : ℝ) (f g : ℝ → ℝ) : Prop where
  finite : IsFiniteMeasure (transported r x (scaledX a r f))
  probability : IsProbabilityMeasure (transported r x (scaledPi a D r x f g))
  ac : transported r x (scaledPi a D r x f g) ≪ transported r x (scaledX a r f)
  exact_ratio : ∀ᵐ v ∂transported r x (scaledX a r f),
    ((transported r x (scaledPi a D r x f g)).rnDeriv
      (transported r x (scaledX a r f)) v).toReal = massRatio a D r x f g v
  zero : ∀ v, f (x+√r*v) = 0 → massRatio a D r x f g v = 0
  positive : 0 < bar a r x f (broad δ)
  upper : Istar a D r (infiniteTest a r x) f g ≤
    ((comparison a+1)*p a)*(1+J a D r (infiniteTest a r x) f g)
  lower : rnCost a (transported r x (scaledPi a D r x f g)) (transported r x (scaledX a r f))
    ≤ Istar a D r (infiniteTest a r x) f g
  holder : (1/a)^a * ((ratio a D r x f g (fun y => broad δ y ^ dual a))^a /
      (bar a r x f (broad δ))^(1/p a)) ≤
    rnCost a (transported r x (scaledPi a D r x f g)) (transported r x (scaledX a r f))

theorem density_chain (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (Fₛ) f g) (hD : 0 < D) (hu : D ≤ 1) (hd : 0 < δ) :
    DensityChain a D r x δ f g := by
  obtain ⟨h₀,h₁,h₂,_⟩ := relative_mass S ha hr he hD
  have hy := broad_mass_pos S ha hr he hD hd
  refine ⟨h₀,h₁,h₂,rn_real S ha hr he hD,fun _ h => ratio_zero h _ _ _,hy,
    star_upper S ha hr he hD hu,?_,?_⟩
  · rw [rnCost,rn_energy S ha hr he hD]
    exact density_energy S ha hr hD x
  have hp := zero_lt_one.trans ha.1
  have hR : 0 ≤ Rₛ := ratio_nn S (infinite_data ha hr x) hD
    (fun y => rpow_nonneg ((broad_data hd).nn (coord r x y)) _)
  rw [rnCost,rn_energy S ha hr he hD,← mul_div_assoc,← mul_rpow (by positivity) hR,
    div_le_iff₀ (rpow_pos_of_pos hy _)]
  exact holder_density S ha hr hD x (broad_data hd)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.DensityChain
#print axioms StableHeat.Growth.Sampling.density_chain

