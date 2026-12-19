import checks.SpatialTransit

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

/-- Pointwise data for the generator. This binds the predictable versions of
both states and the actual likelihood ratio to the analytic coefficients. -/
structure AtSite (X Y : Path Ω) (ξ ξ' : Density Ω) (ρ : Ω × Mark → ℝ≥0∞)
    (w : Ω) (a t x r β D : ℝ) : Prop where
  alpha : a ∈ Ioo (1:ℝ) 2
  coef : β ∈ Icc (0:ℝ) 1
  left : 0 < t-r
  pos : 0 < D
  scene : Scene (ξ r w) (ξ' r w)
  big : Represents (preState X (r,w)) (ξ r w)
  small : Represents (preState Y (r,w)) (ξ' r w)
  gap : D = spread (infiniteTest a (t-r) x) (ξ r w) (ξ' r w)
  rate : ∀ᵐ y ∂marks a, (ρ (w,r,y)).toReal =
    tilt β D (bg a (infiniteTest a (t-r) x) (ξ' r w) y.1)
      (dx a (infiniteTest a (t-r) x) (ξ r w) (ξ' r w) y.1) y.2

lemma AtSite.measures (H : AtSite X Y ξ ξ' ρ w a t x r β D) (φ : ℝ → ℝ) :
    difference Z₀ Z₁ φ = spread φ f₀ g₀ := by
  rw [difference,H.big.eval,H.small.eval,spread]

lemma AtRate.split {J : Fee Ω} {G : ℝ × ℝ → ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hr : 0 < t-r) (hi : Integrable G (marks a))
    (he : ∀ᵐ y ∂marks a, panel J (w,r) y = C/(t-r) * unitPulse y + G y) :
    AtRate a w r (t-r) J (C+(t-r)*∫ y, G y ∂marks a) := by
  have hh := (unitPulse_int ha).const_mul (C/(t-r))
  exact ⟨(hh.add hi).congr (EventuallyEq.symm he),by
    rw [pace,integral_congr_ae he,integral_add hh hi,integral_const_mul,unitPulse_one ha]
    field_simp
    ⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.measures
#print axioms StableHeat.Growth.Sampling.Quadratic.AtRate.split

