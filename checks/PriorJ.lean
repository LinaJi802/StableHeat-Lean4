import checks.GatedSpan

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

def priorJ (a t x : ℝ) (X Y : Path Ω) (ξ ξ' : Density Ω) (q : Ω × ℝ) :=
  J a (testPrior a t x X Y (StableHeat.F a) q.2 q.1) (t-q.2)
    (infiniteTest a (t-q.2) x) (ξ q.2 q.1) (ξ' q.2 q.1)

omit [IsProbabilityMeasure P] in
lemma timed_J (H : Twin N μ η X Y ξ ξ') (t x) : Timed ℱ (priorJ a t x X Y ξ ξ') := by
  have hf : Measurable (Function.uncurry (slide a t x (StableHeat.F a))) :=
    profile_meas H.ha (measurable_const.sub measurable_fst) measurable_const measurable_snd
  have hg : Earlier ℱ (testPrior a t x X Y (StableHeat.F a)) :=
    (show Measurable[pred ℱ] _ from earlier_eval H.high H.ha hf).sub
      (earlier_eval H.low H.ha hf)
  let _ := pred ℱ
  have hr : Measurable (fun q : ℝ × Ω => t-q.1) := measurable_const.sub (past_time ℱ)
  have hv : Measurable (Function.uncurry
      (fun q : ℝ × Ω => infiniteTest a (t-q.1) x)) :=
    profile_meas H.ha (hr.comp measurable_fst) measurable_const measurable_snd
  exact measurable_J (f := fun p : ℝ × Ω => ξ p.1 p.2) (g := fun p : ℝ × Ω => ξ' p.1 p.2)
    (D := fun p : ℝ × Ω => testPrior a t x X Y (StableHeat.F a) p.1 p.2)
    hv H.high.predictable H.low.predictable hg hr a

omit m [IsProbabilityMeasure P] in
lemma read_prior (hw : Wide a h) (hb : b ∈ rect)
    (hp : PriorOK X Y w₀) (hu : 0 ≤ u) (hv : v ≤ E₀) :
    ∀ᵐ r ∂volume.restrict (Ioc u v), preState X (λ₀ r,w₀) = X (λ₀ r) w₀ ∧
      preState Y (λ₀ r,w₀) = Y (λ₀ r) w₀ := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_reclock hw hb.1 hp] with x h hx
  exact h ⟨hu.trans hx.1.le,hx.2.trans hv⟩

omit m [IsProbabilityMeasure P] in
lemma read_J (hw : Wide a h) (hb : b ∈ rect)
    (hp : PriorOK X Y w₀) (hu : 0 ≤ u) (hv : v ≤ E₀) (ξ ξ') :
    ReadsCost (priorJ a (bₜ+h) bₓ X Y ξ ξ') w₀ h bₜ u v
      (jValue X Y ξ ξ' a h (b,w₀)) := by
  filter_upwards [read_prior hw hb hp hu hv] with r hr
  simp only [priorJ,testPrior,Pi.sub_apply,previousEval,hr.1,hr.2]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.timed_J
#print axioms StableHeat.Growth.Sampling.Quadratic.read_prior
#print axioms StableHeat.Growth.Sampling.Quadratic.read_J

