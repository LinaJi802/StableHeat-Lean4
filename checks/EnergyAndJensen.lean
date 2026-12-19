import checks.JensenAsWritten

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

variable {K : ℝ}
local notation "dₛ" => 8*δ*dual a
local notation "Aₛ" => fun y => spatial a C y ^ (-(dₛ))
local notation "Bₛ" => fun y => broad δ y ^ dual a
local notation "Nₛ" => ratio a D r x f g (Aₛ)
local notation "Pₛ" => ratio a D r x f g (spatial a C)

/-- Statements in rescaled coordinates, including both intermediate moments. -/
def DensityResult (a D r x C δ : ℝ) (f g : ℝ → ℝ) : Prop :=
  let X := transported r x (scaledX a r f)
  let ν := transported r x (scaledPi a D r x f g)
  let κ := 8*δ/(p a*a)
  let R := ∫ v, (broad δ v) ^ (1-1/a) ∂ν
  let M := ∫ v, spatial a C v ∂ν
  let U := ∫ v, (spatial a C v) ^ (-κ) ∂ν
  DensityChain a D r x δ f g ∧
    0 < (∫ v, broad δ v ∂X) ∧
    (1/a)^a * (R^a / (∫ v, broad δ v ∂X)^(1/p a)) ≤ rnCost a ν X ∧
    M^(-κ) ≤ U ∧ U ≤ R

theorem Confining.density_result (H : Confining a C K) (S : Scene f g)
    (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (he : D = spread (Fₛ) f g) (hD : 0 < D)
    (hu : D ≤ 1) (hd : 0 < δ) : DensityResult a D r x C δ f g := by
  have hf := density_chain S ha hr he hD hu hd
  have hj := H.jensen_exact S ha hr he hD hd
  have heq : (∫ v, (spatial a C v) ^ (-(8*δ/(p a*a))) ∂πₛ) = Nₛ := by
    rw [← dual_scale ha.1]
    exact transported_ratio S ha hr hD x (H.inverse_below ha hd).1.meas
  unfold DensityResult
  dsimp only
  rw [transported_bar S hr a x (broad_data hd).meas,heq,
    transported_ratio S ha hr hD x (spatial_borel ha C)]
  have he' : (∫ v, (broad δ v) ^ (1-1/a) ∂πₛ) = Rₛ :=
    transported_ratio S ha hr hD x (powered_broad ha.1 hd).meas
  rw [he']
  exact ⟨hf,hf.positive,hf.holder,hj⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.DensityResult
#print axioms StableHeat.Growth.Sampling.Confining.density_result

