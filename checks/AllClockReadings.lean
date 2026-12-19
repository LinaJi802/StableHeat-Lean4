import checks.LogSumsAtCenter
import checks.ClockMaxima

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

variable {σ : Ω → ℝ}
local notation "Dᵇ" => gainFactor t₀ σ Eᵇ * Rᵇ
local notation "Iᵇ" => factorLog Eᵇ
local notation "Jᵇ" => realLog Rᵇ
local notation "Lᵇ" => likeDrift Rᵇ Dᵇ t₀ Eᵇ
local notation "Kᵇ" => logBill Rᵇ Dᵇ
local notation "Aᵇ" => bracket Dᵇ Iᵇ
local notation "Bᵇ" => bracket Dᵇ Jᵇ
local notation "Qᵇ" => localTilt Pᵇ N bₜ t₀ σ Xᵇ Yᵇ Eᵇ
local notation "Sʷ" => Sᵇ (b,w₀)
local notation "r₀" => bₜ+h-r
local notation "u₀" => ξ r w₀
local notation "u₁" => ξ' r w₀
local notation "V₀" => Vᵇ r

local notation "Uʷ" => τ₀ (b,w₀)
local notation "Pʷ" => LogSample.P Sʷ
local notation "ℓ₀" => (ell h/2)
local notation "sᵥ" => λ₀ v
local notation "rᵥ" => bₜ+h-(λ₀ v)

variable (q : Share H z) (hw : Wide a h) (hb : b ∈ rect) (he : 0 < initial μ η a z h b)
    (hσ : Ceiling (fiber P X Y μ η a z h b.1 b.2) N b.1 (halfTime h b) σ
      (G X Y a 1 h b.1 b.2) (currentExp Y (cone a (b.1+h) b.2))
      (earlyB X Y ξ ξ' a h b.1 b.2) (spanTime h b.1/4))
include q hw hb he hσ

local notation "Mᵣ" => martPart a Zᵇ Lᵇ
local notation "Mᵍ" => martPart a (logPart t₀ Xᵇ) (after t₀ Kᵇ)

omit he hσ [IsProbabilityMeasure P] hb in
lemma path_residual_at (hl : Live X Y ξ ξ' a z h (b,w₀))
    (hg : (Sʷ).Good (ell h) (bracketConstant a))
    (ha : RecordFees w₀ a h bₜ Sʷ Lᵇ Aᵇ Kᵇ Bᵇ) (ht : σ w₀ = λ₀ Uʷ)
    (hv : v ∈ Icc ℓ₀ Uʷ) :
    sᵥ ∈ Icc 0 (σ w₀) ∧ Mᵣ sᵥ w₀ = rMart (ell h) Sʷ v ∧
      Mᵍ sᵥ w₀ = gMart (ell h) Sʷ v := by
  have hu : 0 ≤ ℓ₀ := by linarith [hw.lower]
  have hb := (time_domain hl.inRect).1
  have hm := (age_monotone hw.step.1 hb).monotone
  have ht₁ : v ∈ Icc 0 E₀ := ⟨hu.trans hv.1,hv.2.trans hg.horizon.2⟩
  have ht₂ : ℓ₀ ∈ Icc 0 E₀ := ⟨hu,hv.1.trans ht₁.2⟩
  refine ⟨⟨(hw.actual hl.inRect.1 ht₁).1.1, (hm hv.2).trans_eq ht.symm⟩,?_,?_⟩
  · have he := (ha.like.shrink hv.2).amount hw.step.1 hb hu
    change built (pace a (after t₀ Lᵇ)) sᵥ w₀ = _ at he
    rw [like_after] at he
    rw [martPart,he]
    rfl
  have he := (ha.gap.shrink hv.2).amount hw.step.1 hb hu
  change built (pace a (after t₀ Kᵇ)) sᵥ w₀ = _ at he
  rw [martPart,he,logPart,halfTime,min_eq_right (hm hv.1),
    gap_reading hw q.positive hl ht₁,gap_reading hw q.positive hl ht₂,
    add_sub_add_right_eq_sub,gMart,max_eq_right hv.1]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.path_residual_at

