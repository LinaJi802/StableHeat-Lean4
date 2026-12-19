import checks.RelativeCharge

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

variable {V W : Surface}
local notation "W₀" => W r
local notation "H₀" => hValue V₀ W₀ g₀
local notation "K₀" => hJump a β D V₀ W₀ f₀ g₀
local notation "B₀" => relativeFee ρ a Y ξ' V W
local notation "J₀" => (-(U a R₀ W₀ g₀ - U a R₀ V₀ g₀))

lemma quotient_pre (hp : Represents Z₁ g₀) (V W : Surface) :
    relativePrior Y V W r w = hValue (V r) (W r) g₀ := by
  simp only [relativePrior,Pi.div_apply,previousExp,transform,hp.eval,hValue,← exp_sub]
  congr 1
  ring

include H in
lemma AtSite.relative_panel (hv : V r = V₀) (W : Surface) :
    ∀ᵐ y ∂marks a, panel (relativeFee ρ a Y ξ' V W) (w,r) y =
      (hValue V₀ (W r) g₀ * -(U a R₀ (W r) g₀ - U a R₀ V₀ g₀)) / R₀ * unitPulse y +
      hValue V₀ (W r) g₀ * hJump a β D V₀ (W r) f₀ g₀ y := by
  filter_upwards [H.rate] with y hy
  have hp : 0 < pastValue (previousExp Y V) (w,r,y) := exp_pos _
  have he : pastValue (previousExp Y W) (w,r,y) / pastValue (previousExp Y V) (w,r,y) =
      hValue (V r) (W r) g₀ := quotient_pre H.small V W
  simp only [panel,relativeFee,charge,relativeCost,relativeJump,ratioOffset,ratioMark,
    priorCost,linOffset,impulse,expJump]
  rw [quotient_charge _ _ _ _ _ _ _ hp,he,hy]
  simp only [shock,allocate,prev,previousEval,react,H.small.eval,hv,hJump,U,
    ← sub_mul]
  have hr := H.left
  field_simp

include H in
lemma AtSite.relative_rate (hv : V r = V₀)
    (hi : Integrable K₀ (marks a)) :
    AtRate a w r R₀ B₀ (hDrift a β D R₀ V₀ W₀ f₀ g₀) := by
  have he : hDrift a β D R₀ V₀ W₀ f₀ g₀ =
      H₀ * J₀ + R₀ * ∫ y, H₀ * K₀ y ∂marks a := by
    rw [hDrift,integral_const_mul]; ring
  rw [he]
  exact AtRate.split H.alpha H.left (hi.const_mul _) (H.relative_panel hv W)


end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.quotient_pre
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.relative_panel
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.relative_rate

