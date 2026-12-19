import checks.DriftData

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

omit m [IsProbabilityMeasure P] in
lemma intensity_on_clock (hw : Wide a h) (hb : b ∈ rect) (hs : r = λ₀ v) (ht : r ≤ σ w₀)
    (hf : Scene u₀ u₁) (hv : Data V₀) (hD : 0 < D)
    (he : earlyGap X Y a h bₜ bₓ (r,w₀) = D) :
    ∀ᵐ y ∂marks a, ((Dᵇ) (w₀,r,y)).toReal =
      tilt (coefficient h v) D (bg a V₀ u₁ y.1) (dx a V₀ u₀ u₁ y.1) y.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.order,
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with y hy hz
  have hm := age_monotone hw.step.1 (time_domain hb).1
  have hc : shareAt t₀ σ (w₀,r,y) = coefficient h v := by
    have iff' : t₀ < r ↔ ell h / 2 < v := by rw [halfTime,hs,hm.lt_iff_lt]
    by_cases hv : v ≤ ell h/2
    · simp [shareAt,coefficient,hv,mt iff'.mp (not_lt.mpr hv)]
    simp [shareAt,coefficient,hv,iff'.mpr (not_le.mp hv),ht]
  have hE : Eᵇ (w₀,r,y) = boost D (dx a V₀ u₀ u₁ y.1) y.2 := by
    simp only [earlyB,he]
  have hn : 0 ≤ Eᵇ (w₀,r,y) :=
    hE.symm ▸ (boost_bound hD (dx_nn hf hw.alpha hv hy) hz.le).1
  rw [active_change (s := t₀) (σ := σ) hn,hc]
  simp only [earlyChange,hE,tilt]
  have hn' := (coefficient_range h v).1
  rw [hE] at hn
  rw [ENNReal.toReal_ofReal (by positivity)]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.intensity_on_clock

