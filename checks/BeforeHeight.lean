import checks.RatesOnPath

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

lemma below_threshold {L : ℝ → ℝ} (ht : 0 ≤ t) (hr : r ∈ Ico (0:ℝ) (cutTime t L n)) :
    L r ≤ n := by
  by_contra! he
  have hb : BddBelow {s | s = t ∨ (0 ≤ s ∧ (n:ℝ) < L s)} := by
    refine ⟨0,?_⟩
    rintro s (rfl | hs)
    · exact ht
    exact hs.1
  exact (csInf_le hb (show r ∈ {s | s = t ∨ (0 ≤ s ∧ (n:ℝ) < L s)} from
    Or.inr ⟨hr.1,he⟩)).not_gt hr.2

omit [IsProbabilityMeasure P] in
lemma before_height (hw : Wide a h) (hz : 0 < z) (hl : Live X Y ξ ξ' a z h (b,w₀))
    (hg : (Sʷ).Good (ell h) (bracketConstant a)) (hC : Confining a C K)
    (hr : r ∈ Ico (0:ℝ) (λ₀ (κ₀ w₀))) :
    mass (X r w₀) ≤ n ∧ mass (Y r w₀) ≤ n ∧
      ((n:ℝ)+1)⁻¹ ≤ dᵘ r w₀ ∧ 1 ≤ pᵘ r w₀ := by
  have ht := hl.inRect
  have he : Uʷ ∈ Icc (0:ℝ) E₀ := hg.horizon
  have hs := (hw.actual ht.1 (Icc_subset_Icc_right he.2 (cut_range (f := mᵘ (b,w₀)) he.1 n))).1
  have hi : r ∈ Icc (0:ℝ) bₜ := ⟨hr.1,hr.2.le.trans hs.2⟩
  have hv := read_range hw.step.1 hi
  have h₁ : uᵣ < κ₀ w₀ := (age_monotone hw.step.1 (time_domain ht).1).lt_iff_lt.mp
    ((read_inverse hw.step.1 hi).trans_lt hr.2)
  have h₂ := below_threshold (n := n) (L := mᵘ (b,w₀)) he.1 ⟨hv.1,h₁⟩
  have h₃ := (le_max_left _ _).trans h₂
  have h₄ := (le_max_right _ _).trans h₂
  have hk := hl.pi_one hw hz hC hv
  obtain ⟨δ,hδ,hd⟩ := hl.separated_test (Z := Z₀) hw hz
  have hD := hδ.trans_le (hd _ hv).1
  have h₅ : ((n:ℝ)+1)⁻¹ ≤ Δʷ (uᵣ) := by
    rw [inv_le_comm₀ (by positivity) hD]
    exact h₄.trans (by linarith)
  have h₆ : mass (X r w₀) ≤ n := by
    simpa only [oldTime,read_inverse hw.step.1 hi] using h₃
  refine ⟨h₆,(mass_le (hl.onPath.1 _ (Icc_subset_Icc_right ht.1.2 hi))).trans h₆,?_,?_⟩
  · change ((n:ℝ)+1)⁻¹ ≤ dᵘ (λ₀ (uᵣ)) w₀ at h₅
    rwa [read_inverse hw.step.1 hi] at h₅
  change 1 ≤ pᵘ (λ₀ (uᵣ)) w₀ at hk
  rwa [read_inverse hw.step.1 hi] at hk

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.below_threshold
#print axioms StableHeat.Growth.Sampling.Quadratic.before_height

