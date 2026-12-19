import checks.ActualRate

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

local notation "Δʷ" => testGap X Y a h (b,w₀)
local notation "Siteʷ" => fun v => AtSite X Y ξ ξ' (Dᵇ) w₀ a (bₜ+h) bₓ (λ₀ v)
  (coefficient h v) (Δʷ v)

omit [IsProbabilityMeasure P] in
lemma sites_on_path (hw : Wide a h) (hz : 0 < z) (hl : Live X Y ξ ξ' a z h (b,w₀))
    (hg : (Sʷ).Good (ell h) (bracketConstant a)) (hp : PriorOK X Y w₀)
    (ht : σ w₀ = λ₀ Uʷ) :
    ∀ᵐ v ∂volume, v ∈ Icc (0:ℝ) Uʷ → Siteʷ v := by
  have hb : b ∈ rect := hl.inRect
  have hm := age_monotone hw.step.1 (time_domain hb).1
  obtain ⟨δ,hδ,hd⟩ := hl.separated_test (Z := Z₀) hw hz
  filter_upwards [ae_reclock hw hb.1 hp,hl.onPath.zoom hw hb.1,
    ae_reclock hw hb.1 hl.onPath.2] with v hv he hf ht'
  have hr : v ∈ Icc (0:ℝ) E₀ := Icc_subset_Icc_right hg.horizon.2 ht'
  have hu : λ₀ v ≤ σ w₀ := (hm.monotone ht'.2).trans_eq ht.symm
  have hy : 0 < bₜ+h-λ₀ v := by
    have hx : λ₀ v ≤ bₜ := (hw.actual hb.1 hr).1.2
    linarith only [hw.step.1,hx]
  have hD := hδ.trans_le (hd v hr).1
  refine ⟨hw.alpha,coefficient_range _ _,hy,hD,(he hr).1,?_,?_,(he hr).2 _,?_⟩
  · rw [(hv hr).1]
    exact (hf hr).1
  · rw [(hv hr).2]
    exact (hf hr).2
  have hv₀ : Data (Vᵇ (λ₀ v)) := infinite_data hw.alpha hy bₓ
  apply intensity_on_clock hw hb rfl hu (he hr).1 hv₀ hD
  rw [earlyGap,(hv hr).1,(hv hr).2]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.sites_on_path

