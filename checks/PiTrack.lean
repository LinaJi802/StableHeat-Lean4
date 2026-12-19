import checks.DailyTests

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

omit [IsProbabilityMeasure P] in
lemma WindowDay.pi_track (hd : WindowDay a h b u L) (hz : 0 < z)
    (hφ : Tests a d c B C K) (hw : Stᵘ (b,w₀)) (he : σ w₀ = λ₀ Uʷ) :
    TrackOn w₀ a h bₜ s₀ χ₁ pᵘ p₁ Pᵈ (fun x => exp (l₁ x)) m₁ := by
  have ht := (min_le_right u (κ₀ w₀)).trans
    (cut_range (f := mᵘ (b,w₀)) hw.budget.horizon.1 n).2
  have hv := ht.trans hw.path.horizon.2
  have hf := (fees_on_path (σ := σ) hd.wide hz hw.live hw.path hw.prior he hw.drifts
    hφ hd.nonnegative ht).2.1
  have hx : ∀ r ∈ Icc s₀ χ₁, pᵘ (λ₀ r) w₀ = exp (l₁ r) := by
    intro r hr
    have hh := hw.live.pi_one hd.wide hz hφ.spatial (Icc_subset_Icc hd.nonnegative hv hr)
    rw [pi_value_at,lValue,exp_log (zero_lt_one.trans_le hh)]
  refine ⟨hx,?_,hf⟩
  filter_upwards [read_prior hd.wide hd.center hw.prior hd.nonnegative hv,
    ae_restrict_mem measurableSet_Ioc] with r he hr
  rw [← hx r (Ioc_subset_Icc_self hr)]
  simp only [piPrior,piNow,Pi.div_apply,testPrior,testNow,Pi.sub_apply,
    previousEval,currentEval,he.1,he.2]


omit [IsProbabilityMeasure P] in
lemma WindowDay.pi_regular (hd : WindowDay a h b u L)
    (hsc : scale a h ≤ h) (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ))))
    (hφ : Tests a d c B C K) (hw : Stᵘ (b,w₀)) (hp : patch₁) :
    IntegrableOn (reducedDrift Cᵘ s₀ j₁ l₁ m₁) (Ioc s₀ χ₁) ∧
    ∀ᵐ x ∂volume.restrict (Ioc s₀ χ₁), m₁ x ≤ Cᵘ*(1+j₁ x)*exp (l₁ x) := by
  have ht := (min_le_right u (κ₀ w₀)).trans
    (cut_range (f := mᵘ (b,w₀)) hw.budget.horizon.1 n).2
  have hg := hw.live.slows (b := 1) (δ := 1) (Z := Z₀) hd.wide hsc hz hφ hw.path
  exact ⟨hw.live.reduced_regular (Z := Z₀) hd.wide hφ hp hw.path hw.drifts hw.budget hd.after_half ht,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hd.after_half ht) hg⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WindowDay.pi_track
#print axioms StableHeat.Growth.Sampling.Quadratic.WindowDay.pi_regular

