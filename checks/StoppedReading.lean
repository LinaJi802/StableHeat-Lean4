import checks.SampledTracks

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

lemma full_regular : ∀ᵐ p ∂Gᵇ, (Sᵇ p).Regular (ell h) :=
  regular_ae q hy hm hw hsc hz (joint_path q hd hy hm hw hz)

lemma stop_known : AEMeasurable τ₀ Gᵇ :=
  (finish_time q hd hy hm hw hsc hz (fun n => joint_log_meas H hw z (Joint.Round.q n))
    (joint_path q hd hy hm hw hz)).1

lemma clock_point_meas :
    AEMeasurable (fun p => age h p.1.1 (τ₀ p)) Gᵇ := by
  have ht : Measurable (fun p : Sites Ω => p.1.1 + h) := by fun_prop
  have hh := stop_known q hd hy hm hw hz hsc
  exact ht.aemeasurable.sub (ht.aemeasurable.mul hh.neg.exp)

theorem density_known : AEMeasurable F₀ Gᵇ := by
  let U (p : Sites Ω) := age h p.1.1 (τ₀ p)
  have ha : Gᵇ ≪ sample.prod P := withDensity_absolutelyContinuous _ _
  have hr : ∀ᵐ p ∂Gᵇ, p.1 ∈ rect := ha.ae_le (Measure.quasiMeasurePreserving_fst.ae rectangle)
  have hu : AEMeasurable U Gᵇ := clock_point_meas q hd hy hm hw hz hsc
  have hn : ∀ᵐ p ∂Gᵇ, 0 ≤ U p := by
    filter_upwards [hr] with p hp
    exact (physical_range (N := N) (X := X) (Y := Y) (ξ := ξ) (ξ' := ξ') (z := z) hw hp p.2).1
  have ht : Measurable (fun p : Sites Ω => halfTime h p.1) := by unfold halfTime age; fun_prop
  have hd₁ := examine H ha hu hn h
  have hd₂ := examine H ha (hu.min ht.aemeasurable)
    ((hn.and hr).mono fun _ h₁ => le_min h₁.1 (hw.half_in _ h₁.2).1) h
  exact ((aemeasurable_const.mul (hd₁.sub hd₂)).add (accrual H ha h hu)).exp.ennreal_ofReal

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.full_regular
#print axioms StableHeat.Growth.Sampling.Quadratic.stop_known
#print axioms StableHeat.Growth.Sampling.Quadratic.density_known

