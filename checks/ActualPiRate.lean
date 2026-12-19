import checks.RatioJump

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

include H
lemma AtSite.pi_panel (hc : 0 ≤ C) :
    ∀ᵐ y ∂marks a, panel c₀ (w,r) y = (N₀-Π₀*D₀)/(t-r)*unitPulse y + pᵢ y := by
  filter_upwards [H.pi_motion hc,H.rate] with y hy hr
  rw [panel,piFee,charge,H.pi_offset hc,impulse,hy,hr]
  simp only [increment,shift,ratioJump,show Π₀ = PiD D V₀ f₀ g₀ φ₀ from rfl]
  ring

lemma AtSite.pi_rate (hc : 0 ≤ C) :
    AtRate a w r (t-r) c₀ (piDrift a β D (t-r) x f₀ g₀ Φ) := by
  have hv := infinite_data H.alpha H.left x
  have ha : Measurable φ₀ := (spatial_smooth H.alpha C).continuous.measurable.comp
    (show Measurable (coord (t-r) x) by unfold coord; fun_prop)
  have hi := (ratio_integral H.scene H.alpha H.coef hv H.pos ha
    (fun _ => spatial_nn H.alpha hc _) (spatial_data H.alpha hc H.left x) H.left.le).1
  exact AtRate.split H.alpha H.left hi (H.pi_panel hc)

lemma AtSite.log_panel (hc : 0 ≤ C) :
    ∀ᵐ y ∂marks a, panel ℓ₀ (w,r) y = panel c₀ (w,r) y / Π₀ - Lᵢ y := by
  filter_upwards [H.pi_motion hc,H.rate] with y hy hr
  simp only [panel,logFee,piFee,charge,ruleOffset,diffStep,pastValue,H.quotient hc,impulse,
    hy,hr,tilted,field,Sampling.correction,logShift]
  ring

lemma AtSite.log_rate {K : ℝ} (hc : Confining a C K) :
    AtRate a w r (t-r) ℓ₀ (logPiDrift a β D (t-r) x f₀ g₀ Φ) := by
  have hi : Integrable Lᵢ (marks a) :=
    (hc.moments H.scene H.alpha H.coef H.left H.gap H.pos).2.2.1
  have hp := H.pi_rate hc.positive.le
  have hv := hp.1.div_const Π₀
  have he := H.log_panel hc.positive.le
  refine ⟨(hv.sub hi).congr (EventuallyEq.symm he),?_⟩
  rw [pace,integral_congr_ae he,integral_sub hv hi,integral_div,logPiDrift,← hp.2]
  unfold pace
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.pi_panel
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.pi_rate
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.log_panel
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.log_rate

