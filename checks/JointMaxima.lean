import checks.MeasurableMaxima
import checks.TwoMaximalPrices

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace


variable {b : ℝ × ℝ} {w₀ : Ω} {R D : ℝ} {p₀ : Mark}

local notation "Eᵇ" => earlyB X Y ξ ξ' a h (Prod.fst b) (Prod.snd b)
local notation "Vᵇ" => cone a ((Prod.fst b)+h) (Prod.snd b)
local notation "Xᵇ" => Laplace.G X Y a 1 h (Prod.fst b) (Prod.snd b)
local notation "Yᵇ" => currentExp Y Vᵇ
local notation "Zᵇ" => signedLog N (halfTime h b) Xᵇ Yᵇ Eᵇ
local notation "Z₀" => secondLog N X Y ξ ξ' h
local notation "Pᵇ" => fiber P X Y μ η a z h (Prod.fst b) (Prod.snd b)
local notation "Sᵇ" => record X Y ξ ξ' a z h Z₀
local notation "Gᵇ" => Laplace.jointLaw P X Y μ η a z h

variable (q : Share H z) (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R)
  (hm : second μ η z R) (hw : Wide a h)
  (hz : z ≤ exp (-(nSteps h:ℝ)))
include q hd hy hm hw hz

local notation "bₜ" => Prod.fst b
local notation "bₓ" => Prod.snd b
local notation "c₀" => exp (√(ell h)) * z
local notation "uᵣ" => readTime h bₜ r
local notation "τ₀" => finish X Y ξ ξ' a z h Z₀

local notation "λ₀" => age h bₜ
local notation "E₀" => spanTime h bₜ
local notation "t₀" => halfTime h b
local notation "f₀" => fun w => age h bₜ (τ₀ (b,w))

local notation "F₀" => stoppedDensity X Y ξ ξ' a z h Z₀
local notation "H₀" => changedLaw P X Y ξ ξ' μ η a z h Z₀
local notation "Hᵇ" => Measure.withDensity Pᵇ (fun w => F₀ (b,w))
local notation "Rᵇ" => earlyChange X Y ξ ξ' a 1 h bₜ bₓ

variable (hsc : scale a h ≤ h)
include hsc

local notation "H₂" => secondFibers P N X Y ξ ξ' μ η z h


theorem joint_maxima {d₁ d₂ : ℝ} (hu : 0 < d₁) (hv : 0 < d₂) :
    (H₀).real {p | crosses rMart (ell h) d₁ (Sᵇ p)} ≤ ell h/d₁^2 ∧
    (H₀).real {p | crosses gMart (ell h) d₂ (Sᵇ p)} ≤
      20 * bracketConstant a * ell h/d₂^2 := by
  have := second_joint_prob q hd hy hm hw hz hsc
  have h₁ : ∀ᵐ b ∂sample,
      (H₂ b).real {w | crosses rMart (ell h) d₁ (Sᵇ (b,w))} ≤ ell h/d₁^2 ∧
      (H₂ b).real {w | crosses gMart (ell h) d₂ (Sᵇ (b,w))} ≤
        20 * bracketConstant a * ell h/d₂^2 := by
    filter_upwards [rectangle,regular_centers q hd hy hm hw hz hsc,
      live_centers q hd hy hm hw hz] with b hb hR hl
    have he := (Laplace.uniform q hd (tiny_le hz) hy hm hw.step).2 b hb
    obtain ⟨σ,hσ,ht,ht'⟩ := identify_tilt q hw hb he hR
    have hg := center_maxima q hw hb he hσ hu hv hsc hz hl hR ht
    rw [← ht'] at hg
    exact hg
  have J := second_mixture q hd hy hm hw hz hsc
  have hz' := normalized_centers q hd hy hm hw hz hsc
  have hh : 0 < ell h := by linarith [hw.lower]
  have hb := bracketConstant_pos hw.alpha
  exact ⟨J.uniform_event (first_crossing_meas q hd hy hm hw hz hsc d₁)
      hz' (h₁.mono fun _ h => h.1) (by positivity),
    J.uniform_event (second_crossing_meas q hd hy hm hw hz hsc d₂)
      hz' (h₁.mono fun _ h => h.2) (by positivity)⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.joint_maxima

