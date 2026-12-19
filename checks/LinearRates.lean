import checks.SitesOnPath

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

lemma prev_transport {μ : State} {g : ℝ → ℝ} (hp : Represents μ g) (φ : ℝ → ℝ)
    (a r x : ℝ) :
    SPDE.eval μ (transported a r x φ) = bar a r x g (Sampling.move a φ) / r := by
  rw [hp.eval,bar,pair,pair,← integral_div]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp only [transported,mul_div_assoc])

def linearFee (ρ : Ω × Mark → ℝ≥0∞) (a t x : ℝ) (Y : Path Ω) (ξ' : Density Ω)
    (φ : ℝ → ℝ) :=
  charge ρ (linOffset a Y (slide a t x φ) (slideOp a t x φ) ξ') (shock a (slide a t x φ) ξ')

include H in
lemma AtSite.lin (hφ : Data φ) (hm : BB (Sampling.move a φ)) :
    AtRate a w r (t-r) (linearFee ρ a t x Y ξ' φ) (yDrift a β D (t-r) x f₀ g₀ φ) := by
  have hi := (gy H.scene H.alpha H.left H.coef.2 H.pos hφ hm x).1
  refine AtRate.split H.alpha H.left hi ?_
  filter_upwards [H.rate] with y hy
  simp only [linearFee,panel,charge,linOffset,allocate,prev,previousEval,slideOp,
    prev_transport H.small,impulse,hy,shock,slide,yJump]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.prev_transport
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.lin

