import checks.ReadAllPartialDrifts
import checks.InteriorLogReading
import checks.MixtureEventBound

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


lemma first_crossing_meas (d : ℝ) :
    NullMeasurableSet {p | crosses rMart (ell h) d (Sᵇ p)} H₀ := by
  have := second_joint_prob q hd hy hm hw hz hsc
  obtain ⟨Z,hZ,he⟩ := log_before_stop q hd hy hm hw hz hsc
  obtain ⟨D,hD,hv⟩ := read_partial_acc q hd hy hm hw hz hsc LogRates.like (fun _ h => h.like)
  refine crosses_meas (S := Sᵇ) (g := rMart) d (read_stop q hd hy hm hw hz hsc)
    (hZ.sub hD) ?_ (read_mr q hd hy hm hw hz hsc)
  filter_upwards [he,hv] with p hp hv v h
  rw [Pi.sub_apply,hp v h,hv v h,rMart]

lemma second_crossing_meas (d : ℝ) :
    NullMeasurableSet {p | crosses gMart (ell h) d (Sᵇ p)} H₀ := by
  have := second_joint_prob q hd hy hm hw hz hsc
  obtain ⟨Z,hZ,he⟩ := read_partial_gap q hd hy hm hw hz hsc
  obtain ⟨D,hD,hv⟩ := read_partial_acc q hd hy hm hw hz hsc LogRates.gap (fun _ h => h.gap)
  have h₀ := read_G (H := H) (z := z) hw (V := fun _ => ell h/2)
    aemeasurable_const (ae_of_all _ fun _ => by linarith [hw.lower])
  refine crosses_meas (S := Sᵇ) (g := gMart) d (read_stop q hd hy hm hw hz hsc)
    ((hZ.log.sub (h₀.measurable_mk.log.comp (measurable_fst (β := ℝ)))).sub hD) ?_
    (read_mg q hd hy hm hw hz hsc)
  filter_upwards [he,hv,h₀.ae_eq_mk] with p hp hv h₁ v h
  simp only [Pi.sub_apply,Function.comp_apply,hp v h,hv v h,gMart,max_eq_right h.1]
  rw [←h₁]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.first_crossing_meas
#print axioms StableHeat.Growth.Sampling.Quadratic.second_crossing_meas

