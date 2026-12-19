import checks.GapNormalization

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

omit q hw hb he hσ [IsProbabilityMeasure P] in
lemma IsometryAt.same {U V U' V' : Ω → ℝ} (hx : IsometryAt Q U V)
    (hu : U =ᵐ[Q] U') (hv : V =ᵐ[Q] V') :
    IsometryAt Q U' V' := by
  have he : (fun w => (U w)^2) =ᵐ[Q] (fun w => (U' w)^2) :=
    hu.mono fun _ h => congrArg (· ^ 2) h
  exact ⟨hx.mart.congr he,hx.bracket.congr hv,(integral_congr_ae he.symm).trans
    (hx.equals.trans (integral_congr_ae hv))⟩

theorem center_energy (hf : ∀ᵐ w ∂Qᵇ,
    σ w = λ₀ (τ₀ (b,w)) ∧ (Sᵇ (b,w)).Good (ell h) (bracketConstant a) ∧
    RecordFees w a h bₜ (Sᵇ (b,w)) Lᵇ Aᵇ Kᵇ Bᵇ) :
    Integrable (bracket Dᵇ (effLog t₀ σ Eᵇ)) (roll Qᵇ a 0 bₜ) ∧
    Integrable (bracket Dᵇ (onBand t₀ σ Jᵇ)) (roll Qᵇ a 0 bₜ) := by
  have := second_probability q (time_domain hb) hw.step.1 he hσ
  have hm := (second_balance q (time_domain hb) hw.step.1 he hσ).meas
  have hu : 0 ≤ ell h/2 := by linarith [hw.lower]
  constructor
  · have hj := factorLog_mark (earlyB_meas H h bₜ bₓ)
    apply band_energy (B := ell h) hw.step.1 hu hσ.cut hm hj
    filter_upwards [hf] with w hw'
    exact ⟨_,_,hw'.1,hw'.2.2.likeVar,hw'.2.1.estimates.2.2.2.1⟩
  have hj : MarkReal ℱ Jᵇ :=
    (mark_rate (earlyChange_mark H 1 h bₜ bₓ)).unary Real.measurable_log
  apply band_energy (B := 20 * bracketConstant a * ell h) hw.step.1 hu hσ.cut hm hj
  filter_upwards [hf] with w hw'
  exact ⟨_,_,hw'.1,hw'.2.2.gapVar,hw'.2.1.estimates.2.2.2.2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.IsometryAt.same
#print axioms StableHeat.Growth.Sampling.Quadratic.center_energy

