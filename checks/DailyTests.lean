import checks.WindowDay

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

variable (q : Share H z) (hd : WindowDay a h b u L) (he : 0 < initial μ η a z h b)
    (hσ : Ceiling (fiber P X Y μ η a z h b.1 b.2) N b.1 (halfTime h b) σ
      (G X Y a 1 h b.1 b.2) (currentExp Y (cone a (b.1+h) b.2))
      (earlyB X Y ξ ξ' a h b.1 b.2) (spanTime h b.1/4))
    (hφ : Tests a d c B C K)
    (ht : σ =ᵐ[fiber P X Y μ η a z h b.1 b.2] fun w =>
    age h b.1 (finish X Y ξ ξ' a z h (secondLog N X Y ξ ξ' h) (b,w)))
  (hl : ∀ᵐ w ∂localTilt (fiber P X Y μ η a z h b.1 b.2) N b.1 (halfTime h b) σ
    (G X Y a 1 h b.1 b.2) (currentExp Y (cone a (b.1+h) b.2))
    (earlyB X Y ξ ξ' a h b.1 b.2), InWindow N X Y ξ ξ' z h d c B C K (b,w))
include q hd he hσ hφ ht hl
local notation "Spanᵘ" => GatedSpan Qᵇ N (λ₀ u) (Dᵇ) τ (κᵘ) h bₜ s₀ u (Γᵘ) (fun w => J⁰ (b,w))
local notation "Testᵘ" => LocalTests Qᵇ N (λ₀ u) (Dᵇ) τ X Y ξ ξ' n (bₜ+h) bₓ C


theorem daily_tests :
    ∃ τ, LocalTests Qᵇ N (λ₀ u) (Dᵇ) τ X Y ξ ξ' n (bₜ+h) bₓ C ∧
      GatedSpan Qᵇ N (λ₀ u) (Dᵇ) τ (κᵘ) h bₜ s₀ u (Γᵘ) (fun w => J⁰ (b,w)) := by
  have ha : Qᵇ ≪ Pᵇ := withDensity_absolutelyContinuous _ _
  have h₁ := (time_domain hd.center).1
  have hw := hd.wide
  have hb := hd.center
  obtain ⟨τ,hc,hτ⟩ := short_stop (n := n) q hw hb he hd.terminal
  have ht' : ∀ᵐ w ∂Qᵇ, σ w = λ₀ (τ₀ (b,w)) := ha.ae_le ht
  have hae : ∀ᵐ w ∂Qᵇ, τ w = min (λ₀ u) (λ₀ (κ₀ w)) := ha.ae_le hτ
  have hx := local_tests (T := λ₀ u) (τ := τ) (n := n) q hw hb he hσ hφ.spatial
    (hl.mono fun _ hh => ⟨hh.live,hh.path⟩) hd.terminal hc
    (hae.mono fun _ h => h.trans_le (min_le_right _ _))
  refine ⟨τ,hx,hw.alpha,hw.step.1,h₁,hd.nonnegative,hd.start,hx.law,hx.finite,hc,
    gate_flag H hw hb hφ hd.nonnegative hσ.cut ht' M,?_,
    _,timed_J H (bₜ+h) bₓ,hl.mono fun _ h => hd.cost h n⟩
  filter_upwards [hae] with w hh
  exact hh.trans ((age_monotone hw.step.1 h₁).monotone.map_min).symm

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.daily_tests

