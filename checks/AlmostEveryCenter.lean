import checks.CenterIsometries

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

omit hsc in
lemma live_centers : ∀ᵐ b ∂sample, ∀ᵐ w ∂fibers P X Y μ η a z h b,
    Live X Y ξ ξ' a z h (b,w) :=
  (sample_mixture q hd hy hm hw hz).sections (U := Live X Y ξ ξ' a z h)
    (live_ae q (tiny_le hz) hy hm hw)

theorem log_centers : ∀ᵐ b ∂sample,
    LogIdentities (H₂ b) (ell h) (fun w => Sᵇ (b,w)) := by
  filter_upwards [rectangle,regular_centers q hd hy hm hw hz hsc,
    live_centers q hd hy hm hw hz] with b hb hR hl
  have he := (Laplace.uniform q hd (tiny_le hz) hy hm hw.step).2 b hb
  obtain ⟨σ,hσ,ht,hu⟩ := identify_tilt q hw hb he hR
  have hg := center_isometries q hw hb he hσ hsc hz hl hR ht
  rw [← hu] at hg
  exact hg

lemma joint_good : ∀ᵐ p ∂H₀, (Sᵇ p).Good (ell h) (bracketConstant a) := by
  have ha : H₀ ≪ Gᵇ := withDensity_absolutelyContinuous _ _
  apply ha.ae_le
  filter_upwards [live_ae q (tiny_le hz) hy hm hw,full_regular q hd hy hm hw hz hsc]
    with p hl hr
  exact hl.good hw hsc ⟨q.positive,hz⟩ hr

lemma read_stop : AEMeasurable τ₀ H₀ :=
  (stop_known q hd hy hm hw hz hsc).mono_ac (withDensity_absolutelyContinuous _ _)

lemma read_log : AEMeasurable (fun p => (Sᵇ p).R (τ₀ p)) H₀ := by
  have hF : AEMeasurable F₀ H₀ :=
    (density_known q hd hy hm hw hz hsc).mono_ac (withDensity_absolutelyContinuous _ _)
  refine hF.ennreal_toReal.log.congr (ae_of_all _ fun p => ?_)
  change log ((F₀ p).toReal) = _
  rw [stoppedDensity,ENNReal.toReal_ofReal (exp_pos _).le,Real.log_exp]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.live_centers
#print axioms StableHeat.Growth.Sampling.Quadratic.log_centers
#print axioms StableHeat.Growth.Sampling.Quadratic.joint_good
#print axioms StableHeat.Growth.Sampling.Quadratic.read_stop
#print axioms StableHeat.Growth.Sampling.Quadratic.read_log

