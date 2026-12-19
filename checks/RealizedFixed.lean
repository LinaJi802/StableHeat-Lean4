import checks.RealizedMoving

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

variable {d c K : ℝ}
local notation "Y₁" => ySpeed X Y ξ ξ' a h d (b,w₀)
local notation "L₁" => lSpeed X Y ξ ξ' a h C (b,w₀)
local notation "P₁" => piSpeed X Y ξ ξ' a h C (b,w₀)
local notation "Yᵈ" => linearFee (Dᵇ) a (bₜ+h) bₓ Y ξ' (guardTest a d)
local notation "Pᵈ" => piFee (Dᵇ) a (bₜ+h) bₓ X Y ξ ξ' (spatial a C)
local notation "Lᵈ" => logFee (Dᵇ) a (bₜ+h) bₓ X Y ξ ξ' (spatial a C)

variable {τ : Ω → ℝ}
local notation "mᵘ" => cutHeight X Y a h
local notation "pᵘ" => piNow a (bₜ+h) bₓ X Y (spatial a C)
local notation "dᵘ" => testNow a (bₜ+h) bₓ X Y (StableHeat.F a)
local notation "κ₀" => fun w => cutTime (τ₀ (b,w)) (mᵘ (b,w)) n


local notation "jʷ" => jValue X Y ξ ξ' a h (b,w₀)
local notation "Y⁰" => yValue Y a h d
local notation "Y¹" => ySpeed X Y ξ ξ' a h d
local notation "L⁰" => lValue X Y a h C
local notation "L¹" => lSpeed X Y ξ ξ' a h C
local notation "J⁰" => jValue X Y ξ ξ' a h

local notation "Vᵘ" => fun p => cutTime (τ₀ p) (mᵘ p) n
local notation "Yᵘ" => fun p => fluctuation 0 (Vᵘ p) (Y⁰ p) (Y¹ p)
local notation "Lᵘ" => fun p => fluctuation ℓ₀ (Vᵘ p) (L⁰ p) (L¹ p)
local notation "Stᵘ" => InWindow N X Y ξ ξ' z h d c B C K


local notation "r₁" => fun v => bₜ+h-λ₀ v
local notation "f₁" => fun v => ξ (λ₀ v) w₀
local notation "g₁" => fun v => ξ' (λ₀ v) w₀
local notation "V₁" => fun v => infiniteTest a (r₁ v) bₓ
local notation "Φ" => spatial a C
local notation "ratio₁" => fun v => ratio a (Δʷ v) (r₁ v) bₓ (f₁ v) (g₁ v)

/- The two generator bounds on the actual stopped clock. -/
omit [IsProbabilityMeasure P] in
theorem fixed_path (hw : Wide a h) (hsc : scale a h ≤ h)
    (hz : z ∈ Ioc (0:ℝ) (exp (-(nSteps h:ℝ))))
    (hf : Stᵘ (b,w₀)) (he : σ w₀ = λ₀ Uʷ) (hc : 0 ≤ C)
    (φ : ℝ → ℝ) (hφ : Data φ) (hm : BB (Sampling.move a φ)) :
    ∀ᵐ v ∂volume.restrict (Ioc (0:ℝ) Uʷ),
      (∃ d : ℝ, AtRate a w₀ (λ₀ v) (r₁ v) (linearFee (Dᵇ) a (bₜ+h) bₓ Y ξ' φ) d ∧
        d ≤ bar a (r₁ v) bₓ (g₁ v) (killed a φ) +
          (p a)⁻¹ * ratio₁ v (powerTest a φ)) ∧
      (∃ d : ℝ, AtRate a w₀ (λ₀ v) (r₁ v) Pᵈ d ∧
        d ≤ ratio₁ v (genF a Φ) +
          ratioConstant a * (1+J a (Δʷ v) (r₁ v) (V₁ v) (f₁ v) (g₁ v)) * ratio₁ v Φ) := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hq : ∀ᵐ v : ℝ ∂volume, v ≠ (Sʷ).E := by rw [ae_iff]; simp
  filter_upwards [sites_on_path (σ := σ) hw hz.1 hf.live hf.path hf.prior he,hq] with v hs hn hv
  have hp := hs (Ioc_subset_Icc_self hv)
  have ht : v ∈ Ico 0 (Sʷ).E :=
    ⟨hv.1.le,lt_of_le_of_ne (hv.2.trans hf.path.law.gstops.1.2) hn⟩
  have hu : Δʷ v ≤ 1 :=
    (hf.live.small (Z := Z₀) hw hsc hz.2 ht).trans (by linarith [hw.step.2])
  exact ⟨hp.gy_bound hφ hm,hp.gpi_bound hc hu⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.fixed_path

