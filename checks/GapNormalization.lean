import checks.RecordFees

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

omit [IsProbabilityMeasure P] in
lemma gap_reading (hw : Wide a h) (hz : 0 < z) (hl : Live X Y ξ ξ' a z h (b,w₀))
    (hv : v ∈ Icc (0:ℝ) E₀) :
    log (Xᵇ (λ₀ v) w₀) = log ((Sʷ).G v) + log z := by
  obtain ⟨_,_,hp⟩ := hl.separated_test (Z := Z₀) hw hz
  have he : (Sʷ).G v = Xᵇ (λ₀ v) w₀ / z := by
    simpa only [one_mul] using! G_div X Y a 1 h bₜ bₓ z (λ₀ v) w₀
  rw [← Real.log_mul (hp v hv).2.ne' hz.ne',he,div_mul_cancel₀ _ hz.ne']

omit [IsProbabilityMeasure P] in
lemma gap_normalization (hw : Wide a h) (hz : 0 < z) (hl : Live X Y ξ ξ' a z h (b,w₀))
    (hg : (Sʷ).Good (ell h) (bracketConstant a)) :
    logPart t₀ Xᵇ (λ₀ Uʷ) w₀ =
      log ((Sʷ).G (max ℓ₀ Uʷ)) - log ((Sʷ).G ℓ₀) := by
  have hT : ℓ₀ ∈ Icc (0:ℝ) E₀ := by
    have he : ell h - 1 ≤ E₀ := hg.domain.1
    constructor <;> linarith [hw.lower]
  have hm := (age_monotone hw.step.1 (time_domain hl.inRect).1).monotone
  unfold logPart halfTime
  rcases le_total Uʷ ℓ₀ with h|h
  · rw [max_eq_left h,min_eq_left (hm h),sub_self,sub_self]
  rw [max_eq_right h,min_eq_right (hm h),gap_reading (v := Uʷ) hw hz hl hg.horizon,
    gap_reading hw hz hl hT,add_sub_add_right_eq_sub]

omit [IsProbabilityMeasure P] in
lemma path_residual (hw : Wide a h) (hz : 0 < z) (hl : Live X Y ξ ξ' a z h (b,w₀))
    (hg : (Sʷ).Good (ell h) (bracketConstant a))
    (ha : RecordFees w₀ a h bₜ Sʷ Lᵇ Aᵇ Kᵇ Bᵇ) (ht : σ w₀ = λ₀ Uʷ) :
    residualAt a Zᵇ Lᵇ σ w₀ = (Sʷ).mr (ell h) ∧
    residualAt a (logPart t₀ Xᵇ) (after t₀ Kᵇ) σ w₀ = (Sʷ).mg (ell h) := by
  have hu : 0 ≤ ell h/2 := by linarith [hw.lower]
  have hb : 0 ≤ bₜ := (time_domain hl.inRect).1
  have he := ha.like.amount hw.step.1 hb hu
  change built (pace a (after t₀ Lᵇ)) _ w₀ = _ at he
  rw [like_after] at he
  unfold residualAt
  rw [ht,gap_normalization hw hz hl hg]
  exact ⟨congrArg (fun d => Zᵇ (λ₀ Uʷ) w₀ - d) he,
    congrArg (fun d => log ((Sʷ).G (max ℓ₀ Uʷ)) - log ((Sʷ).G ℓ₀) - d)
      (ha.gap.amount hw.step.1 hb hu)⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.gap_reading
#print axioms StableHeat.Growth.Sampling.Quadratic.gap_normalization
#print axioms StableHeat.Growth.Sampling.Quadratic.path_residual

