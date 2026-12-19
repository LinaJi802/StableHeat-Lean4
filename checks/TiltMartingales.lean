import checks.LikelihoodOnClock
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


theorem clocked_martingales :
    WeightedLaw H₀ sample (mixing μ η a z h) H₂ ∧
    ∀ᵐ u ∂sample, ∃ hu : u ∈ rect,
    let G := fibers P X Y μ η a z h u
    let T := spanTime h u.1
    IsProbabilityMeasure G ∧ IsProbabilityMeasure (H₂ u) ∧
    ∃ L : Icc (0:ℝ) T → Ω → ℝ,
      Martingale L (clockFiltration ℱ hw.step.1 (time_domain hu).1) G ∧
      (∀ᵐ w ∂G, ∀ i : Icc (0:ℝ) T,
        L i w = LogSample.ratio (ell h) (Sᵇ (u,w)) i.val ∧
        L i w ∈ Ioc 0 (exp (i.val/4))) ∧
      ∀ i : Icc (0:ℝ) T, ∀ A, MeasurableSet[ℱ (age h u.1 i.val)] A →
        H₂ u A = ∫⁻ w in A, ENNReal.ofReal (L i w) ∂G := by
  refine ⟨second_mixture q hd hy hm hw hz hsc,?_⟩
  filter_upwards [rectangle,regular_centers q hd hy hm hw hz hsc] with u hu hR
  have he := (Laplace.uniform q hd (tiny_le hz) hy hm hw.step).2 u hu
  exact ⟨hu,fiber_prob q (time_domain hu) hw.step.1 he,
    fiber_second_prob q hw hu he hR,ratio_martingale q hw hu he hR⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.clocked_martingales

