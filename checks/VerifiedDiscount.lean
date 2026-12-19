import checks.DiscountSections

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


lemma discount_joint (hL : 0 ≤ L) (hu : u ∈ Ioo (ell h/2+L) (ell h-1)) :
    Centered H₀ Πᵘ := by
  have := second_joint_prob q hd hy hm hw hz hsc
  have h₀ : 0 ≤ s₀ := by linarith only [hu.1,hw.lower]
  have hr := window_measurable q hd hy hm hw hz hsc hφ
  have hs := discount_sections (δ := δ) (β := β) (M := M) (n := n)
    q hd hy hm hw hz hsc hφ hL hu
  have hf := ReadOn.discounted (u := u) (L := L) hr.old hr.log hr.cost hr.piRate
    (read_stop q hd hy hm hw hz hsc) (height_measurable q hd hy hm hw hz hsc hφ n)
    h₀ (hφ.logCost hw.alpha).le M
  refine (second_mixture q hd hy hm hw hz hsc).center (Y := Πᵘ) hf
    (integrable_const (exp M)) ?_ hs
  filter_upwards [in_window q hd hy hm hw hz hsc hφ] with p hh
  have hl := hh.1.live.slows (b := β) (δ := δ) (Z := Z₀)
    hw hsc ⟨q.positive,hz⟩ hφ hh.1.path
  rw [neg_le_iff_add_nonneg,add_comm]
  exact (reduced_nonnegative hu.1.le hl (cut_range (f := mᵘ p) hh.1.budget.horizon.1 n).2 (Y⁰ p) M)

theorem verified_discount (hL : 0 ≤ L) :
    ∀ᵐ u ∂days (ell h) L, ∀ n, Centered H₀ (Windows.localMoment Qᵘ P⁰ Cᵘ L M u n) :=
  (days_in _ _).mono fun _ hu _ => discount_joint q hd hy hm hw hz hsc hφ hL hu

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.discount_joint
#print axioms StableHeat.Growth.Sampling.Quadratic.verified_discount

