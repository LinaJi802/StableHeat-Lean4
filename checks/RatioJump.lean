import checks.RatioInput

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

local notation "dx₀" => dx a V₀ f₀ g₀
local notation "m₀" => increment a D V₀ f₀ g₀ φ₀ Π₀
local notation "N₀" => heatPart a D (t-r) x f₀ g₀ Φᵃ
local notation "D₀" => heatPart a D (t-r) x f₀ g₀ Fᵃ
local notation "pᵢ" => ratioJump a β D V₀ f₀ g₀ φ₀
local notation "Lᵢ" => tilted a β D V₀ f₀ g₀ φ₀ Π₀ (Sampling.correction Π₀)

lemma carrier_mark (y : ℝ × ℝ) :
    I₀ Φᵃ (w,r,y) = dx₀ y.1*y.2 * φ₀ y.1 := by
  rw [test_mark]
  simp only [zoom,carrier,coord,dx,offset,infiniteTest,centered]
  ring

lemma denominator_mark (y : ℝ × ℝ) :
    I₀ Fᵃ (w,r,y) = dx₀ y.1*y.2 := test_mark _

include H
lemma AtSite.pi_motion (hc : 0 ≤ C) :
    ∀ᵐ y ∂marks a, i₀ (w,r,y) = m₀ y := by
  have hv := infinite_data H.alpha H.left x
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae H.scene.order,
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with y hy hz
  simp only [piMark,ratioMark,pastValue,H.numerator hc,H.denominator,carrier_mark,denominator_mark]
  rw [mul_div_cancel_right₀ _ H.pos.ne',mul_comm Π₀ D]
  exact quotient_jump H.pos (dx_nn H.scene H.alpha hv hy) hz.le _ _

lemma AtSite.pi_offset (hc : 0 ≤ C) (y : ℝ × ℝ) :
    k₀ (w,r,y) = (N₀-Π₀*D₀)/(t-r)*unitPulse y -
      (φ₀ y.1-Π₀)*(dx₀ y.1/D*y.2) := by
  have hu : BB (Sampling.move a Φᵃ) := by rw [carrier_spatial H.alpha]; exact bell_move_bb _ _
  simp only [piCost,ratioOffset,pastValue,H.numerator hc,H.denominator,
    H.test_cost hu,H.test_cost (profile_move_bb H.alpha),carrier_mark,denominator_mark]
  have hd := H.pos
  field_simp
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.carrier_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.denominator_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.pi_motion
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.pi_offset

