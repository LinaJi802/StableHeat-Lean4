import checks.LogSumsAtCenter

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

structure LogIdentities (Q : Measure Ω) (l : ℝ) (S : Ω → LogSample) : Prop where
  like : IsometryAt Q (fun w => (S w).mr l) (fun w => (S w).vr l)
  gap : IsometryAt Q (fun w => (S w).mg l) (fun w => (S w).vg l)
  nonneg : ∀ᵐ w ∂Q, 0 ≤ (S w).vr l ∧ 0 ≤ (S w).vg l

omit q hw hb he hσ [IsProbabilityMeasure P] m in
lemma bracket_pos (ρ : Ω × Mark → ℝ≥0∞) (J : Fee Ω) (r : ℝ) (w : Ω) (a) :
    0 ≤ built (pace a (bracket ρ J)) r w :=
  integral_nonneg fun _ => integral_nonneg fun _ =>
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

theorem center_isometries (hsc : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (hl : ∀ᵐ w ∂Pᵇ, Live X Y ξ ξ' a z h (b,w))
    (hR : ∀ᵐ w ∂Pᵇ, (Sᵇ (b,w)).Regular (ell h))
    (ht : σ =ᵐ[Pᵇ] (f₀)) :
    LogIdentities Qᵇ (ell h) (fun w => Sᵇ (b,w)) := by
  have := fiber_prob q (time_domain hb) hw.step.1 he
  have M := fiber_model q (time_domain hb) hw.step.1 he
  have hi := fiber_start q (time_domain hb) hw.step.1 he
  obtain ⟨hx,hy⟩ := center_log_limits q hw hb he hσ hsc hz hl hR ht
  obtain ⟨hr,hg⟩ := M.box_variances hσ (mul_pos q.positive he) hi hw.alpha hx
  refine ⟨IsometryAt.same hr Filter.EventuallyEq.rfl (hy.mono fun _ h => h.1),
    IsometryAt.same hg Filter.EventuallyEq.rfl (hy.mono fun _ h => h.2),?_⟩
  filter_upwards [hy] with w hw'
  rw [← hw'.1,← hw'.2]
  exact ⟨bracket_pos ..,bracket_pos ..⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.LogIdentities.nonneg
#print axioms StableHeat.Growth.Sampling.Quadratic.bracket_pos
#print axioms StableHeat.Growth.Sampling.Quadratic.center_isometries

