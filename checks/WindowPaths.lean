import checks.MixtureMean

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

variable {τ : Ω → ℝ} {ρ : Ω × Mark → ℝ≥0∞}
open Joint

structure InWindow (N : Noise a P ℱ) (X Y : Path Ω) (ξ ξ' : Density Ω)
    (z h d c B C K : ℝ) (p : (ℝ × ℝ) × Ω) : Prop where
  live : Live X Y ξ ξ' a z h p
  prior : PriorOK X Y p.2
  path : (record X Y ξ ξ' a z h (secondLog N X Y ξ ξ' h) p).Good (ell h) (bracketConstant a)
  drifts : FiniteDrifts X Y ξ ξ' a h d C p (finish X Y ξ ξ' a z h (secondLog N X Y ξ ξ' h) p)
  budget : WindowControl (ell h) (finish X Y ξ ξ' a z h (secondLog N X Y ξ ξ' h) p)
    c B (K+ratioConstant a) (yValue Y a h d p) (lValue X Y a h C p)
    (jValue X Y ξ ξ' a h p) (ySpeed X Y ξ ξ' a h d p) (lSpeed X Y ξ ξ' a h C p)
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

theorem in_window :
    ∀ᵐ p ∂H₀, Stᵘ p ∧ Y⁰ p 0 ≤ initialRoof a d D * R := by
  have hi := verified_tilt q hd hy hm hw hz hsc
  have hu : H₀ ≪ Gᵇ := withDensity_absolutelyContinuous _ _
  have hv : H₀ ≪ sample.prod P := changed_ac _ _ _ _ _ _ _ _ _ _ _
  filter_upwards [joint_good q hd hy hm hw hz hsc,hu.ae_le (live_ae q (tiny_le hz) hy hm hw),
    hv.ae_le ((Measure.quasiMeasurePreserving_snd (μ := sample)).ae (prior_ok H)),
    drift_local q hy hm hw hsc hz hφ hi,ready q hd hy hm hw hsc hz hφ hi] with p hg hl hp hf hr
  exact ⟨⟨hl,hp,hg,hf.1,hr.2.2.1⟩,hr.2.1⟩

theorem window_centers :
    ∀ᵐ b ∂sample, ∀ᵐ w ∂H₂ b, Stᵘ (b,w) :=
  (second_mixture q hd hy hm hw hz hsc).sections
    ((in_window q hd hy hm hw hz hsc hφ).mono fun _ h => h.1)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.in_window
#print axioms StableHeat.Growth.Sampling.Quadratic.window_centers

