import checks.GainBySampling

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}


variable {Ω : Type*} {ρ : Ω × Mark → ℝ≥0∞}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {x h z d D β : ℝ} {b : ℝ × ℝ}
  {w : Ω} {φ : ℝ → ℝ}
open Laplace Joint
local notation "f₀" => ξ r w
local notation "g₀" => ξ' r w
local notation "V₀" => infiniteTest a (t-r) x
local notation "Z₀" => preState X (r,w)
local notation "Z₁" => preState Y (r,w)

variable (H : AtSite X Y ξ ξ' ρ w a t x r β D)
local notation "R₀" => t-r
local notation "A₀" => slide a t x
local notation "A₁" => slideOp a t x

local notation "Fᵃ" => StableHeat.F a
local notation "Φ" => spatial a C
local notation "Φᵃ" => carrier a (spatial a C)
local notation "L₀" => testPrior a t x X Y
local notation "K₀" => testCost a t x X Y ξ ξ'
local notation "I₀" => testMark a t x ξ ξ'
local notation "Π₀" => ratio a D (t-r) x f₀ g₀ Φ
local notation "φ₀" => centered (t-r) x Φ
local notation "p₀" => piPrior a t x X Y Φ
local notation "k₀" => piCost a t x X Y ξ ξ' Φ
local notation "i₀" => piMark a t x X Y ξ ξ' Φ
local notation "c₀" => piFee ρ a t x X Y ξ ξ' Φ
local notation "ℓ₀" => logFee ρ a t x X Y ξ ξ' Φ


include H

/-- (4.11) for the actual compensator, expressed per unit of logarithmic time. -/
theorem AtSite.gy_bound (hφ : Data φ) (hm : BB (Sampling.move a φ)) :
    ∃ d : ℝ, AtRate a w r (t-r) (linearFee ρ a t x Y ξ' φ) d ∧
      d ≤ bar a (t-r) x g₀ (killed a φ) +
        (p a)⁻¹ * ratio a D (t-r) x f₀ g₀ (powerTest a φ) :=
  ⟨_,H.lin hφ hm,(gy H.scene H.alpha H.left H.coef.2 H.pos hφ hm x).2⟩

/-- (4.12) while the sampled difference is small. -/
theorem AtSite.gpi_bound (hc : 0 ≤ C) (hu : D ≤ 1) :
    ∃ d : ℝ, AtRate a w r (t-r) c₀ d ∧
      d ≤ ratio a D (t-r) x f₀ g₀ (genF a Φ) +
        ratioConstant a * (1+J a D (t-r) V₀ f₀ g₀)*Π₀ :=
  ⟨_,H.pi_rate hc,(gpi_by_covariance H.scene H.alpha H.coef H.left H.gap H.pos hu hc).2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.gy_bound
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.gpi_bound

