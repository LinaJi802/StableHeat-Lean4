import checks.PathRates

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

structure RecordFees (w : Ω) (a h t : ℝ) (S : LogSample)
    (L A K B : Fee Ω) : Prop where
  like : FeeOn w a h t (ell h/2) (S.stop (ell h)) L (fun v => (S.P v).like)
  likeVar : FeeOn w a h t (ell h/2) (S.stop (ell h)) A (fun v => (S.P v).likeVar)
  gap : FeeOn w a h t (ell h/2) (S.stop (ell h)) K (fun v => (S.P v).gap)
  gapVar : FeeOn w a h t (ell h/2) (S.stop (ell h)) B (fun v => (S.P v).gapVar)

omit [IsProbabilityMeasure P] in
theorem path_fees (hw : Wide a h) (hz : 0 < z) (hl : Live X Y ξ ξ' a z h (b,w₀))
    (hg : (Sʷ).Good (ell h) (bracketConstant a)) (hp : PriorOK X Y w₀)
    (ht : σ w₀ = λ₀ Uʷ) :
    RecordFees w₀ a h bₜ Sʷ Lᵇ Aᵇ Kᵇ Bᵇ := by
  have hx := path_rates hw hz hl hg hp ht
  exact ⟨⟨hg.drift.like,hx.mono fun _ h => h.1⟩,
    ⟨hg.drift.likeVar,hx.mono fun _ h => h.2.1⟩,
    ⟨hg.drift.gap,hx.mono fun _ h => h.2.2.1⟩,
    ⟨hg.drift.gapVar,hx.mono fun _ h => h.2.2.2⟩⟩

omit [IsProbabilityMeasure P] in
lemma path_energy (hw : Wide a h) (hb : b ∈ rect)
    (ha : RecordFees w₀ a h bₜ Sʷ Lᵇ Aᵇ Kᵇ Bᵇ) (ht : σ w₀ = λ₀ Uʷ) :
    built (pace a (bracket Dᵇ (likeJump t₀ Eᵇ))) (σ w₀) w₀ = (Sʷ).vr (ell h) ∧
    built (pace a (bracket Dᵇ (after t₀ Jᵇ))) (σ w₀) w₀ = (Sʷ).vg (ell h) := by
  have hu : 0 ≤ ell h/2 := by linarith [hw.lower]
  have he : likeJump t₀ Eᵇ = after t₀ Iᵇ := rfl
  rw [ht,he,bracket_after,bracket_after]
  exact ⟨ha.likeVar.amount hw.step.1 (time_domain hb).1 hu,
    ha.gapVar.amount hw.step.1 (time_domain hb).1 hu⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.path_fees
#print axioms StableHeat.Growth.Sampling.Quadratic.path_energy

