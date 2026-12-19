import checks.SamplingAtStopping
import checks.VerifiedTilt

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


theorem actual_mass_exit {L : ℝ} (hc : Envelope a C)
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w / z)) ∂shifted P X Y z) ≤ L) :
    (H₀).real {b | SourceStop.first (capital X Y) (exp (√(ell h))*z) b.2 ≤ ↑b.1.1} ≤
      AtExit.decay a C R D L h := by
  have hz' := hz.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
  exact AtExit.exit_bound q hd hc hy hm hw hz' hl (verified_tilt q hd hy hm hw hz hsc)

theorem verified_optional_stop {L : ℝ} (hc : Envelope a C)
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w / z)) ∂shifted P X Y z) ≤ L) :
    IsProbabilityMeasure H₀ ∧
    (H₀).real (LogSample.premature (ell h) Sᵇ) ≤ stopError a C D R L h ∧
    ∀ᵐ p ∂H₀, (Sᵇ p).total (ell h) ≤ 9*spanTime h p.1.1 :=
  optional_stop q hd hc hy hm hw hsc hz hl (verified_tilt q hd hy hm hw hz hsc)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.actual_mass_exit
#print axioms StableHeat.Growth.Sampling.Quadratic.verified_optional_stop

