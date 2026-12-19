import checks.AlmostEveryCenter
import checks.ActiveIntensity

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


theorem actual_log_limits :
    ∀ᵐ u ∂sample,
      ∃ σ : Ω → ℝ,
        let R := earlyChange X Y ξ ξ' a 1 h u.1 u.2
        let E := earlyB X Y ξ ξ' a h u.1 u.2
        let s := halfTime h u
        let D := gainFactor s σ E * R
        let Q := H₂ u
        Cutoff ℱ u.1 σ ∧
        σ =ᵐ[Q] (fun w => age h u.1 (τ₀ (u,w))) ∧
        Balance N Q u.1 D ∧
        (∀ᵐ v ∂roll Q a 0 u.1, D v =
          earlyChange X Y ξ ξ' a (shareAt s σ v) h u.1 u.2 v) ∧
        LogLimits Q N u.1 s σ R D E
          (fun w => (Sᵇ (u,w)).mr (ell h)) (fun w => (Sᵇ (u,w)).mg (ell h)) := by
  filter_upwards [rectangle,regular_centers q hd hy hm hw hz hsc,
    live_centers q hd hy hm hw hz] with b hb hR hl
  have he := (Laplace.uniform q hd (tiny_le hz) hy hm hw.step).2 b hb
  obtain ⟨σ,hσ,ht,hu⟩ := identify_tilt q hw hb he hR
  have h₁ := (center_log_limits q hw hb he hσ hsc hz hl hR ht).1
  have h₂ := second_balance q (time_domain hb) hw.step.1 he hσ
  have h₃ := second_intensity (s := halfTime h b) (σ := σ) q (time_domain hb) hw.step.1 he
  rw [←hu] at h₁ h₂ h₃
  refine ⟨σ,hσ.cut,(withDensity_absolutelyContinuous _ _).ae_le ht,h₂,?_,h₁⟩
  filter_upwards [h₃] with v hv
  have h' := congrArg ENNReal.ofReal hv
  simp only [Pi.mul_apply,gainFactor,earlyChange] at h'
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.ofReal_toReal ENNReal.ofReal_ne_top] at h'
  exact h'

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.actual_log_limits

