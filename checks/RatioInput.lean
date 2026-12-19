import checks.RatioKernel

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

lemma profile_move_bb (ha : a ∈ Ioo (1:ℝ) 2) : BB (Sampling.move a (StableHeat.F a)) := by
  have he : Sampling.move a (StableHeat.F a) = Growth.source a (StableHeat.F a) := by
    ext y
    rw [profile_move ha,damp,p_recip,← rpow_split ha.1 ((spectral.1 a ha).positive y).le]
    rfl
  rw [he]
  exact (power_data (profile_data ha) (zero_le_one.trans ha.1.le)).toBB

lemma test_mark (y : ℝ × ℝ) :
    I₀ φ (w,r,y) = dx a (zoom a (t-r) x φ) f₀ g₀ y.1 * y.2 := by
  simp only [testMark,Pi.sub_apply,shock,slide,bg,dx,offset,base]
  ring

include H
lemma AtSite.denominator : L₀ Fᵃ r w = D := by
  exact (H.measures V₀).trans H.gap.symm

lemma AtSite.quotient (hc : 0 ≤ C) : p₀ r w = Π₀ := by
  rw [piPrior,Pi.div_apply,Pi.div_apply,H.denominator]
  exact (congrArg (· / D) (H.measures _)).trans
    (ratio_eq H.scene H.alpha H.left hc D x)

lemma AtSite.numerator (hc : 0 ≤ C) : L₀ Φᵃ r w = Π₀ * D := by
  rw [← H.quotient hc,piPrior,Pi.div_apply,Pi.div_apply,H.denominator,div_mul_cancel₀ _ H.pos.ne']

lemma AtSite.test_cost (hm : BB (Sampling.move a φ)) (y : ℝ × ℝ) :
    K₀ φ (w,r,y) = heatPart a D (t-r) x f₀ g₀ φ * D/(t-r)*unitPulse y - I₀ φ (w,r,y) := by
  let V := zoom a (t-r) x (Sampling.move a φ)
  have hv : BB V := zoom_bb hm _ _ _
  have hp : heatPart a D (t-r) x f₀ g₀ φ * D =
      bar a (t-r) x f₀ (Sampling.move a φ) - bar a (t-r) x g₀ (Sampling.move a φ) := by
    rw [heatPart,div_mul_cancel₀ _ H.pos.ne',bar,bar,pair,pair,← integral_sub
      (H.scene.high.integral hv) (H.scene.low.integral hv)]
    exact integral_congr_ae (ae_of_all _ fun _ => sub_mul _ _ _)
  rw [hp]
  simp only [testCost,testMark,Pi.sub_apply,linOffset,allocate,prev,previousEval,
    slideOp,prev_transport H.big,prev_transport H.small]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.profile_move_bb
#print axioms StableHeat.Growth.Sampling.Quadratic.test_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.denominator
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.quotient
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.numerator
#print axioms StableHeat.Growth.Sampling.Quadratic.AtSite.test_cost

