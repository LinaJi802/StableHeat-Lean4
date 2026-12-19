import checks.AllClockReadings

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

theorem center_maxima {d₁ d₂ : ℝ} (hd : 0 < d₁) (hd' : 0 < d₂) (hsc : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (hl : ∀ᵐ w ∂Pᵇ, Live X Y ξ ξ' a z h (b,w))
    (hR : ∀ᵐ w ∂Pᵇ, (Sᵇ (b,w)).Regular (ell h))
    (ht : σ =ᵐ[Pᵇ] (f₀)) :
    (Qᵇ).real {w | crosses rMart (ell h) d₁ (Sᵇ (b,w))} ≤ ell h/d₁^2 ∧
    (Qᵇ).real {w | crosses gMart (ell h) d₂ (Sᵇ (b,w))} ≤
      20 * bracketConstant a * ell h/d₂^2 := by
  have := second_probability q (time_domain hb) hw.step.1 he hσ
  have := fiber_prob q (time_domain hb) hw.step.1 he
  have M := fiber_model q (time_domain hb) hw.step.1 he
  have ha : Qᵇ ≪ Pᵇ := withDensity_absolutelyContinuous _ _
  have hf : ∀ᵐ w ∂Qᵇ, σ w = λ₀ (τ₀ (b,w)) ∧ (Sᵇ (b,w)).Good (ell h) (bracketConstant a) ∧
      RecordFees w a h bₜ (Sᵇ (b,w)) Lᵇ Aᵇ Kᵇ Bᵇ := by
    apply ha.ae_le
    filter_upwards [hl,hR,ht,M.balance.ac.ae_le (prior_ok H)] with w hl' hR' ht' hp
    have hg := hl'.good hw hsc ⟨q.positive,hz⟩ hR'
    exact ⟨ht',hg,path_fees hw q.positive hl' hg hp ht'⟩
  obtain ⟨hx,hy⟩ := center_log_limits q hw hb he hσ hsc hz hl hR ht
  have hi := fiber_start q (time_domain hb) hw.step.1 he
  have h₁ : ∀ᵐ w ∂Qᵇ, built (pace a (bracket Dᵇ (likeJump t₀ Eᵇ))) (σ w) w ≤ ell h :=
    (hf.and hy).mono fun _ h => h.2.1.le.trans h.1.2.1.estimates.2.2.2.1
  have h₂ : ∀ᵐ w ∂Qᵇ, built (pace a (bracket Dᵇ (after t₀ Jᵇ))) (σ w) w ≤
      20 * bracketConstant a * ell h :=
    (hf.and hy).mono fun _ h => h.2.2.le.trans h.1.2.1.estimates.2.2.2.2
  have H₁ := M.maximal_bound hσ (mul_pos q.positive he) hi hx h₁ h₂ hd hd'
  have hr := (hf.and (ha.ae_le hl)).mono (fun w h v hv =>
    path_residual_at (v := v) q hw h.2 h.1.2.1 h.1.2.2 h.1.1 hv)
  constructor
  · refine (real_event_bound (t := bₜ) (h := h) (S := fun w => Sᵇ (b,w)) ?_).trans H₁.1
    exact hr.mono fun w hw v hv => ⟨(hw v hv).1,(hw v hv).2.1⟩
  refine (real_event_bound (t := bₜ) (h := h) (S := fun w => Sᵇ (b,w)) ?_).trans H₁.2
  exact hr.mono fun w hw v hv => ⟨(hw v hv).1,(hw v hv).2.2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.center_maxima

