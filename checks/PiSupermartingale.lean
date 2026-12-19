import checks.KilledWeight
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


variable (hL : 0 ≤ L) (hu : u ∈ Ioo (ell h/2+L) (ell h-1))
include hL hu


/-- The process in step 5 has an actual nonnegative supermartingale version
for almost every sampled centre, with the second change of law. -/
theorem pi_supermartingale : ∀ᵐ b ∂sample, ∃ ht : 0 ≤ b.1,
    ∃ F : Icc s₀ u → Ω → ℝ, Supermartingale F
      (windowFiltration ℱ hw.step.1 ht s₀ u) (H₂ b) ∧
    (∀ r w, 0 ≤ F r w) ∧ (∀ r, F r =ᵐ[H₂ b] fun w =>
      killedPi X Y ξ ξ' a h d C Cᵘ u L M (τ₀ (b,w)) b r.1 w) := by
  filter_upwards [rectangle,regular_centers q hd hy hm hw hz hsc,
    paths_over_centers q hd hy hm hw hz hsc hφ] with b hb hR hl
  have he := (Laplace.uniform q hd (tiny_le hz) hy hm hw.step).2 b hb
  obtain ⟨σ,hσ,ht,hu'⟩ := identify_tilt q hw hb he hR
  have he' : H₂ b = _ := hu'
  rw [he'] at hl ⊢
  have hday : WindowDay a h b u L := ⟨hw,hb,hL,hu⟩
  have hP : IsProbabilityMeasure (localTilt (fiber P X Y μ η a z h b.1 b.2)
      N b.1 (halfTime h b) σ (G X Y a 1 h b.1 b.2) (currentExp Y (cone a (b.1+h) b.2))
      (earlyB X Y ξ ξ' a h b.1 b.2)) := second_probability q (time_domain hb) hw.step.1 he hσ
  have ha : fiber P X Y μ η a z h b.1 b.2 ≪ P := withDensity_absolutelyContinuous _ _
  have Hf := fiber_falling (M := M) q hday he hσ hφ ht (hl.mono fun _ h => h.1) hsc hz
    (hl.mono fun _ h => h.2.1) ((withDensity_absolutelyContinuous _ _).ae_le (ha.ae_le H.high.cadlag))
  obtain ⟨F,hF,h₀,h₁⟩ := Hf.supermartingale hw.step.1 (time_domain hb).1
  refine ⟨(time_domain hb).1,F,hF,h₀,fun r => (h₁ r).trans ?_⟩
  filter_upwards [hl] with w h'
  exact killed_eq hday q.positive hφ h'.1 r.2

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.pi_supermartingale

