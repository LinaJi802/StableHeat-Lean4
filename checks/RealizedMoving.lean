import checks.RealizedDrift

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

variable {δ β L M ρ D₁ : ℝ}
local notation "s₀" => (u-L)
local notation "κᵘ" => fun w => min u (κ₀ w)
local notation "Γᵘ" => fun w => gate L (τ₀ (b,w)) M (Y⁰ (b,w)) (L⁰ (b,w)) u
local notation "Cᵘ" => (K+ratioConstant a)
local notation "P⁰" => piSpeed X Y ξ ξ' a h C
local notation "H⁰" => laplaceValue Y a β δ h
local notation "H¹" => laplaceSpeed X Y ξ ξ' a β δ h
local notation "Qᵘ" => observed X Y ξ ξ' a z h d C β δ Z₀

local notation "p₁" => piPrior a (bₜ+h) bₓ X Y (spatial a C)
local notation "j₁" => J⁰ (b,w₀)
local notation "m₁" => P⁰ (b,w₀)
local notation "l₁" => L⁰ (b,w₀)
local notation "χ₁" => κᵘ w₀
local notation "patch₁" => Covered X Y ξ ξ' a h (b,w₀) (LogSample.E Sʷ)
local notation "read₁" => Detected X Y ξ ξ' a h (b,w₀) (LogSample.E Sʷ)
local notation "Wᵘ" => stream a (bₜ+h) (λ₀ u) bₓ β δ
local notation "W⁰" => relativeNow Y Vᵇ Wᵘ
local notation "Wᵖ" => relativePrior Y Vᵇ Wᵘ
local notation "Wᵈ" => relativeFee (Dᵇ) a Y ξ' Vᵇ Wᵘ
local notation "H₁" => H⁰ (b,w₀) u
local notation "H₂" => H¹ (b,w₀) u
local notation "U₁" => min u Uʷ

/- Inequality (4.15) for the actual charge per unit of the reversed clock.
The multiplier on the lower bound is the left limit. -/
omit m [IsProbabilityMeasure P] in
theorem WindowDay.gh_bound (hd : WindowDay a h b u L)
    (hδ : δ ∈ Ioo (0:ℝ) (1/4)) (hβ : exp 1 < β)
    (hR : WeightBounds a δ ρ D₁) (hv : v ∈ Ioc s₀ u) (hh : Siteʷ v) :
    AtRate a w₀ (λ₀ v) (bₜ+h-λ₀ v) Wᵈ (H₂ v) ∧
      H₂ v ∈ Icc (-(lossRate a ρ β (u-v)) * Wᵖ (λ₀ v) w₀) 0 := by
  have he := hd.stream_rate hδ hβ hv hh
  refine ⟨he.1,?_,he.2⟩
  have hs := hR.drift β hβ (u-v) (sub_nonneg.mpr hv.2) _ hh.left bₓ _ _ hh.scene
    (hh.pos.trans_eq hh.gap)
  rw [← hh.gap] at hs
  rw [quotient_pre hh.small,stream_at hd.wide.alpha hd.wide.step.1 (time_domain hd.center).1
    ((exp_pos _).trans hβ).le hδ.1 hv.2]
  exact hs

omit [IsProbabilityMeasure P] in
theorem WindowDay.gh_path (hd : WindowDay a h b u L)
    (hδ : δ ∈ Ioo (0:ℝ) (1/4)) (hβ : exp 1 < β)
    (hR : WeightBounds a δ ρ D₁)
    (hz : 0 < z) (hw : Stᵘ (b,w₀)) (he : σ w₀ = λ₀ Uʷ) :
    ∀ᵐ v ∂volume.restrict (Ioc s₀ U₁),
    AtRate a w₀ (λ₀ v) (bₜ+h-λ₀ v) Wᵈ (H₂ v) ∧
      H₂ v ∈ Icc (-(lossRate a ρ β (u-v)) * Wᵖ (λ₀ v) w₀) 0 := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [sites_on_path (σ := σ) hd.wide hz hw.live hw.path hw.prior he] with v hs hv
  refine hd.gh_bound hδ hβ hR ⟨hv.1,hv.2.trans (min_le_left _ _)⟩ ?_
  exact hs ⟨hd.nonnegative.trans hv.1.le,hv.2.trans (min_le_right _ _)⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WindowDay.gh_bound
#print axioms StableHeat.Growth.Sampling.Quadratic.WindowDay.gh_path

