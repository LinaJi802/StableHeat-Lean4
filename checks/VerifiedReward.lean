import checks.MobileRead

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

variable (q : Share H z) (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R)
  (hm : second μ η z R) (hw : Wide a h)
  (hz : z ≤ exp (-(nSteps h:ℝ)))
include q hd hy hm hw hz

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

variable (hsc : scale a h ≤ h)
include hsc

local notation "H₂" => secondFibers P N X Y ξ ξ' μ η z h

variable {d c K : ℝ}
local notation "mᵘ" => cutHeight X Y a h
local notation "Y⁰" => yValue Y a h d
local notation "Y¹" => ySpeed X Y ξ ξ' a h d
local notation "L⁰" => lValue X Y a h C
local notation "L¹" => lSpeed X Y ξ ξ' a h C
local notation "J⁰" => jValue X Y ξ ξ' a h
local notation "ℓ₀" => (ell h/2)
local notation "Vᵘ" => fun p => cutTime (τ₀ p) (mᵘ p) n
local notation "Yᵘ" => fun p => fluctuation 0 (Vᵘ p) (Y⁰ p) (Y¹ p)
local notation "Lᵘ" => fun p => fluctuation ℓ₀ (Vᵘ p) (L⁰ p) (L¹ p)
local notation "Stᵘ" => InWindow N X Y ξ ξ' z h d c B C K

variable (hφ : Tests a d c B C K)
include hφ

variable {δ β L M ρ D₁ : ℝ}
local notation "s₀" => (u-L)
local notation "Cᵘ" => (K+ratioConstant a)
local notation "P⁰" => piSpeed X Y ξ ξ' a h C
local notation "H⁰" => laplaceValue Y a β δ h
local notation "H¹" => laplaceSpeed X Y ξ ξ' a β δ h
local notation "Qᵘ" => observed X Y ξ ξ' a z h d C β δ Z₀
local notation "Πᵘ" => Windows.localMoment Qᵘ P⁰ Cᵘ L M u n
local notation "Bᵘ" => Windows.centeredAt Qᵘ a ρ β L M u n
local notation "Covᵘ" => fun p => Covered X Y ξ ξ' a h p (LogSample.E (Sᵇ p)) ∧
  Detected X Y ξ ξ' a h p (LogSample.E (Sᵇ p))


variable (hδ : δ ∈ Ioo (0:ℝ) (1/4)) (hβ : exp 1 < β)
  (hρ : WeightBounds a δ ρ D₁) (hL : L = period δ β)
include hδ hβ hρ hL

theorem reward_sections (hu : u ∈ Ioo (ell h/2+L) (ell h-1)) :
    ∀ᵐ b ∂sample, Centered (H₂ b) (fun w => Bᵘ (b,w)) := by
  have hpos : 0 ≤ L := hL.symm ▸ (period_pos hδ.1 (log_gt_one hβ).le).le
  filter_upwards [rectangle,regular_centers q hd hy hm hw hz hsc,
    paths_over_centers q hd hy hm hw hz hsc hφ] with b hb hR hl
  have he := (Laplace.uniform q hd (tiny_le hz) hy hm hw.step).2 b hb
  obtain ⟨σ,hσ,ht,hu'⟩ := identify_tilt q hw hb he hR
  have he' : H₂ b = _ := hu'
  rw [he'] at hl ⊢
  exact reward_center (δ := δ) (β := β) (M := M) (n := n) q (show WindowDay a h b u L from ⟨hw,hb,hpos,hu⟩) he hσ hφ ht
    (hl.mono fun _ h => h.1) hδ hβ hρ hL (hl.mono fun _ h => h.2.2)

lemma reward_joint (hu : u ∈ Ioo (ell h/2+L) (ell h-1)) :
    Centered H₀ Bᵘ := by
  have := second_joint_prob q hd hy hm hw hz hsc
  have hpos : 0 ≤ L := hL.symm ▸ (period_pos hδ.1 (log_gt_one hβ).le).le
  have h₀ : 0 ≤ s₀ := by linarith only [hu.1,hw.lower]
  have hr := window_measurable q hd hy hm hw hz hsc hφ
  have hp := joint_paths q hd hy hm hw hz hsc hφ
  have hv := mobile_read (z := z) H hw ((exp_pos _).trans hβ).le hδ.1
    (hp.mono fun _ h => h.1.live.inRect) u
  have hs := reward_sections (M := M) (n := n) q hd hy hm hw hz hsc hφ hδ hβ hρ hL hu
  have hf := ReadOn.test (u := u) (L := L) hr.old hr.log hr.cost hv.2
    (read_stop q hd hy hm hw hz hsc) (height_measurable q hd hy hm hw hz hsc hφ n)
    h₀ hw.alpha hρ.rate (large_b hβ) hv.1 M
  refine (second_mixture q hd hy hm hw hz hsc).center (Y := Bᵘ) hf
    (integrable_const (3:ℝ)) ?_ hs
  filter_upwards [hp] with p hh
  have hd' : WindowDay a h p.1 u L := ⟨hw,hh.1.live.inRect,hpos,hu⟩
  exact hd'.reward_lower (n := n) (M := M) hδ hβ hρ hL q.positive hh.1 hh.2.2

theorem verified_reward :
    ∀ᵐ u ∂days (ell h) L, ∀ n, Centered H₀ (Windows.centeredAt Qᵘ a ρ β L M u n) :=
  (days_in _ _).mono fun _ hu _ => reward_joint q hd hy hm hw hz hsc hφ hδ hβ hρ hL hu

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.reward_sections
#print axioms StableHeat.Growth.Sampling.Quadratic.reward_joint
#print axioms StableHeat.Growth.Sampling.Quadratic.verified_reward

