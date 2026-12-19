import checks.MixtureNorm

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

lemma read_mr : AEMeasurable (fun p => (Sᵇ p).mr (ell h)) H₀ :=
  (read_log q hd hy hm hw hz hsc).sub
    (read_acc q hd hy hm hw hz hsc LogRates.like (fun _ h => h.like))

lemma read_mg : AEMeasurable (fun p => (Sᵇ p).mg (ell h)) H₀ := by
  have ht := read_stop q hd hy hm hw hz hsc
  have hv : 0 ≤ ell h/2 := by linarith [hw.lower]
  have h₁ := read_G (H := H) (z := z) hw (V := fun _ => ell h/2)
    aemeasurable_const (ae_of_all _ fun _ => hv)
  have h₂ := read_G (H := H) hw (V := fun p => max (ell h/2) (τ₀ p))
    (aemeasurable_const.max ht) (ae_of_all _ fun _ => hv.trans (le_max_left _ _))
  exact (h₂.log.sub h₁.log).sub
    (read_acc q hd hy hm hw hz hsc LogRates.gap (fun _ h => h.gap))

theorem joint_mr : IsometryAt H₀ (fun p => (Sᵇ p).mr (ell h)) (fun p => (Sᵇ p).vr (ell h)) := by
  have := second_joint_prob q hd hy hm hw hz hsc
  have hv := read_acc q hd hy hm hw hz hsc LogRates.likeVar (fun _ h => h.likeVar)
  apply (second_mixture q hd hy hm hw hz hsc).isometry (B := ell h)
    (read_mr q hd hy hm hw hz hsc) hv
  · exact (joint_good q hd hy hm hw hz hsc).mono fun _ h => h.estimates.2.2.2.1
  filter_upwards [log_centers q hd hy hm hw hz hsc] with b hb
  exact ⟨hb.like,hb.nonneg.mono fun _ h => h.1⟩

theorem joint_mg : IsometryAt H₀ (fun p => (Sᵇ p).mg (ell h)) (fun p => (Sᵇ p).vg (ell h)) := by
  have := second_joint_prob q hd hy hm hw hz hsc
  have hv := read_acc q hd hy hm hw hz hsc LogRates.gapVar (fun _ h => h.gapVar)
  apply (second_mixture q hd hy hm hw hz hsc).isometry (B := 20 * bracketConstant a * ell h)
    (read_mg q hd hy hm hw hz hsc) hv
  · exact (joint_good q hd hy hm hw hz hsc).mono fun _ h => h.estimates.2.2.2.2
  filter_upwards [log_centers q hd hy hm hw hz hsc] with b hb
  exact ⟨hb.gap,hb.nonneg.mono fun _ h => h.2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.read_mr
#print axioms StableHeat.Growth.Sampling.Quadratic.read_mg
#print axioms StableHeat.Growth.Sampling.Quadratic.joint_mr
#print axioms StableHeat.Growth.Sampling.Quadratic.joint_mg

