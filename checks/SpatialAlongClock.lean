import checks.SpatialBounds
import checks.JointDrifts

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
local notation "Dᵇ" => gainFactor t₀ f₀ Eᵇ * Rᵇ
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

local notation "r₁" => fun v => bₜ+h-λ₀ v
local notation "f₁" => fun v => ξ (λ₀ v) w₀
local notation "g₁" => fun v => ξ' (λ₀ v) w₀
local notation "V₁" => fun v => infiniteTest a (r₁ v) bₓ
local notation "Φ" => spatial a C
local notation "ratio₁" => fun v => ratio a (Δʷ v) (r₁ v) bₓ (f₁ v) (g₁ v)


def CutoffEvidence : Prop :=
    ∀ᵐ v ∂volume.restrict (Ioc (0:ℝ) Uʷ),
      SpatialBounds a (coefficient h v) (Δʷ v) (r₁ v) bₓ d C (f₁ v) (g₁ v)

omit [IsProbabilityMeasure P] in
lemma cutoff_path (hw : Wide a h) (hz : 0 < z) (ht : Tests a d c B C K)
    (hf : Stᵘ (b,w₀)) (he : σ w₀ = λ₀ Uʷ) :
    CutoffEvidence (N := N) (z := z) (h := h) (b := b) (w₀ := w₀)
      (d := d) (C := C) (X := X) (Y := Y) (ξ := ξ) (ξ' := ξ') := by
  unfold CutoffEvidence
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [sites_on_path (σ := σ) hw hz hf.live hf.path hf.prior he] with v hs hv
  have hp := hs (Ioc_subset_Icc_self hv)
  exact spatial_bounds ht.spatial hp.scene hp.alpha hw.power hp.coef hp.left hp.gap hp.pos
    ht.guard.le

variable (q : Share H z) (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R)
  (hm : second μ η z R) (hw : Wide a h) (hz : z ≤ exp (-(nSteps h:ℝ)))
  (hsc : scale a h ≤ h) (hφ : Tests a d c B C K)
include q hd hy hm hw hz hsc hφ


theorem joint_cutoffs :
    ∀ᵐ p ∂H₀, CutoffEvidence (N := N) (z := z) (h := h) (b := p.1) (w₀ := p.2)
      (d := d) (C := C) (X := X) (Y := Y) (ξ := ξ) (ξ' := ξ') := by
  filter_upwards [in_window q hd hy hm hw hz hsc hφ] with p hp
  exact cutoff_path (σ := fun w => age h p.1.1 (τ₀ (p.1,w))) hw q.positive hφ hp.1 rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.cutoff_path
#print axioms StableHeat.Growth.Sampling.Quadratic.joint_cutoffs

