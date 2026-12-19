import checks.UnitMean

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

variable (q : Share H z) (hw : Wide a h) (hb : b ∈ rect) (he : 0 < initial μ η a z h b)
    (hσ : Ceiling (fiber P X Y μ η a z h b.1 b.2) N b.1 (halfTime h b) σ
      (G X Y a 1 h b.1 b.2) (currentExp Y (cone a (b.1+h) b.2))
      (earlyB X Y ξ ξ' a h b.1 b.2) (spanTime h b.1/4))
include q hw hb he hσ

local notation "Y⁰" => yValue Y a h d
local notation "Y¹" => ySpeed X Y ξ ξ' a h d
local notation "L⁰" => lValue X Y a h C
local notation "L¹" => lSpeed X Y ξ ξ' a h C
local notation "J⁰" => jValue X Y ξ ξ' a h
local notation "Vᵘ" => fun p => cutTime (τ₀ p) (mᵘ p) n
local notation "Yᵘ" => fun p => fluctuation 0 (Vᵘ p) (Y⁰ p) (Y¹ p)
local notation "Lᵘ" => fun p => fluctuation ℓ₀ (Vᵘ p) (L⁰ p) (L¹ p)
local notation "Stᵘ" => InWindow N X Y ξ ξ' z h d c B C K

variable (hφ : Tests a d c B C K)
  (ht : σ =ᵐ[fiber P X Y μ η a z h b.1 b.2] fun w =>
    age h b.1 (finish X Y ξ ξ' a z h (secondLog N X Y ξ ξ' h) (b,w)))
  (hl : ∀ᵐ w ∂localTilt (fiber P X Y μ η a z h b.1 b.2) N b.1 (halfTime h b) σ
    (G X Y a 1 h b.1 b.2) (currentExp Y (cone a (b.1+h) b.2))
    (earlyB X Y ξ ξ' a h b.1 b.2), InWindow N X Y ξ ξ' z h d c B C K (b,w))
include ht hl hφ

variable [IsFiniteMeasure Q] {ρ : Ω × Mark → ℝ≥0∞}

omit q he hσ ht hl in
lemma center_tests (hx : LocalTests Q N bₜ ρ τ X Y ξ ξ' n (bₜ+h) bₓ C)
    (hτ' : ∀ᵐ w ∂Q, τ w = λ₀ (κ₀ w))
    (hy' : ∀ᵐ w ∂Q, 0 ≤ Y⁰ (b,w) (κ₀ w) ∧
      FeeOn w a h bₜ 0 (κ₀ w) (linearFee ρ a (bₜ+h) bₓ Y ξ' (guardTest a d)) (Y¹ (b,w)) ∧
      (∫ r in Ioc (0:ℝ) (κ₀ w), Y¹ (b,w) r) ≤ B*(2*ell h))
    (hl' : ∀ᵐ w ∂Q, 0 ≤ L⁰ (b,w) (κ₀ w) ∧
      FeeOn w a h bₜ ℓ₀ (κ₀ w) (logFee ρ a (bₜ+h) bₓ X Y ξ ξ' (spatial a C)) (L¹ (b,w)) ∧
      (∫ r in Ioc ℓ₀ (κ₀ w), L¹ (b,w) r) ≤ (K+ratioConstant a)*(20*ell h)) :
    Centered Q (fun w => Yᵘ (b,w)) ∧ Centered Q (fun w => Lᵘ (b,w)) := by
  have h₀ := (time_domain hb).1
  have h₁ : 0 ≤ ell h/2 := by linarith only [hw.lower]
  have h₂ : λ₀ 0 ∈ Icc (0:ℝ) bₜ := by
    rw [(span_endpoints hw.step.1 h₀).2.1]
    exact ⟨le_rfl,h₀⟩
  constructor
  · exact (hx.guard hφ.guard.le).unit_clock (σ := κ₀) (Z := fun w => Y⁰ (b,w)) (Z' := fun w => Y¹ (b,w)) (B := B*(2*ell h)) hx.law hx.finite
      hw.step.1 h₀ le_rfl h₂ hτ' (fun _ _ => rfl) hy'
  exact hx.logPi.unit_clock (σ := κ₀) (Z := fun w => L⁰ (b,w)) (Z' := fun w => L¹ (b,w)) (B := (K+ratioConstant a)*(20*ell h)) hx.law hx.finite
    hw.step.1 h₀ h₁ (hw.half_in b hb) hτ' (fun _ _ => rfl) hl'

theorem center_values :
    Centered Qᵇ (fun w => Yᵘ (b,w)) ∧ Centered Qᵇ (fun w => Lᵘ (b,w)) := by
  have ha : Qᵇ ≪ Pᵇ := withDensity_absolutelyContinuous _ _
  have hprob : IsProbabilityMeasure Qᵇ := second_probability (t := bₜ) (x := bₓ) q (time_domain hb) hw.step.1 he hσ
  obtain ⟨τ,hc,hτ⟩ := height_stop (b := b) q hw hb he n
  have h₀ := (time_domain hb).1
  have hτ' : ∀ᵐ w ∂Qᵇ, τ w = λ₀ (κ₀ w) := ha.ae_le hτ
  have ht' : ∀ᵐ w ∂Qᵇ, σ w = λ₀ (τ₀ (b,w)) := ha.ae_le ht
  have hx := local_tests (b := b) (T := bₜ) (τ := τ) (n := n) q hw hb he hσ hφ.spatial
    (hl.mono fun _ hw' => ⟨hw'.live,hw'.path⟩) ⟨h₀,le_rfl⟩ hc
    (hτ'.mono fun _ h => h.le)
  have h₁ : 0 ≤ ell h/2 := by linarith only [hw.lower]
  refine center_tests (n := n) (N := N) (z := z) (Q := Qᵇ) (ρ := Dᵇ) hw hb hφ hx hτ' ?_ ?_
  · filter_upwards [hl,ht'] with w hh hs
    have ht' := cut_range (f := mᵘ (b,w)) hh.budget.horizon.1 n
    have hf := (fees_on_path (σ := σ) (b := b) (w₀ := w) (N := N) (v := κ₀ w) hw q.positive hh.live hh.path hh.prior hs hh.drifts hφ
      le_rfl ht'.2).1
    exact ⟨hh.budget.old_nn _ ht',hf,hh.budget.old_charge ht' hf.int⟩
  filter_upwards [hl,ht'] with w hh hs
  have ht' := cut_range (f := mᵘ (b,w)) hh.budget.horizon.1 n
  have hf := (fees_on_path (σ := σ) (b := b) (w₀ := w) (N := N) (v := κ₀ w) hw q.positive hh.live hh.path hh.prior hs hh.drifts hφ
    h₁ ht'.2).2.2
  exact ⟨hh.budget.log_nn _ (Icc_subset_Icc_right (le_max_right _ _) ht'),hf,
    hh.budget.log_charge ht' hf.int⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.center_values

