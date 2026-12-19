import checks.VerifiedOptionalStop
import checks.SeparateBoundaries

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


open LogSample

theorem second_ratio :
    (∀ᵐ p ∂Gᵇ,
      (∀ t : ℝ, 0 ≤ t → LogSample.ratio (ell h) (Sᵇ p) t ∈ Ioc 0 (exp (t/4))) ∧
      (F₀ p = ENNReal.ofReal (LogSample.ratio (ell h) (Sᵇ p) (Sᵇ p).T)) ∧
      ((Sᵇ p).stop (ell h) ≤ ell h/2 →
        (∀ t, LogSample.ratio (ell h) (Sᵇ p) t = 1) ∧ (∀ f, acc (ell h) ((Sᵇ p).stop (ell h)) f = 0))) := by
  have hz' := hz.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have J := verified_tilt q hd hy hm hw hz hsc
  filter_upwards [live_ae q hz' hy hm hw,J.regular] with p hp hj
  have hg := hp.good hw hsc ⟨q.positive,hz⟩ hj
  refine ⟨fun _ ht => ratio_bound hg ht,?_,fun h => ⟨(silent hg h).1,(silent hg h).2.1⟩⟩
  rw [LogSample.ratio,min_eq_right hg.horizon.2]
  rfl

theorem two_boundaries :
    IsProbabilityMeasure H₀ ∧
    (H₀).real {p | hitR (ell h) (Sᵇ p)} ≤ (1024/9)/ell h ∧
    (H₀).real {p | hitJ (ell h) (Sᵇ p)} ≤
      exp (-ell h/10)/floorGap a R D + (2000*bracketConstant a)/ell h := by
  have hz' := hz.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have J := verified_tilt q hd hy hm hw hz hsc
  let _ := Laplace.probability q hd hz' hy hm hw.step
  let _ := J.probability
  have hM := J.moments hw (live_ae q hz' hy hm hw) hsc ⟨q.positive,hz⟩
  have hl : 0 < ell h := by linarith [hw.lower]
  refine ⟨inferInstance,hM.likelihood_boundary hl,(hM.cost_boundary hl).trans (add_le_add ?_ le_rfl)⟩
  change (H₀).real (lowSample X Y a z h) ≤ _
  rw [measureReal_def,J.past _ (low_meas H hw z) (low_past H hw z)]
  exact low_probability q hd hz' hy hm hw

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.second_ratio
#print axioms StableHeat.Growth.Sampling.Quadratic.two_boundaries

