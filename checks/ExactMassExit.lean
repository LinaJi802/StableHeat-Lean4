import checks.ExitSecondInequality
import checks.StoppingBound

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}


open SourceStop


namespace AtExit
open Laplace
variable {τ : Ω → ℝ} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "R₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z

local notation "K₀" => exp (√(ell h)) * z
local notation "σ₁" => clipped (capital X Y) (exp (√(ell h))*z)
local notation "A₁" => reached (capital X Y) (exp (√(ell h))*z)


theorem payment (q : Share H z) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R) (hw : Wide a h)
    (L : TiltInput P ℱ X Y u u' μ η a z h Z) (hc : 0 < normGap μ η a z h)
    (hf : Envelope a C) :
    H₁ (event Mₜ K₀) ≤ (2 * (ENNReal.ofReal (normGap μ η a z h))⁻¹) *
      (ENNReal.ofReal C * ∫⁻ w in A₁, rest a h (σ₁ w) ∂Q₀) := by
  refine (first_bound q hz hy hm hw L hc).trans ?_
  exact mul_le_mul_right
    (second_bound q (bounded H _) (hit_read H _) hw.step.1 hf) _

lemma cost_cap (q : Share H z) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R) (hw : Wide a h)
    (L : TiltInput P ℱ X Y u u' μ η a z h Z) (hc : 0 < normGap μ η a z h)
    (hf : Envelope a C) :
    (H₁).real (event Mₜ K₀) ≤ (80*C/normGap μ η a z h) * (Q₀).real A₁ := by
  let _ := q.prob
  have he : (∫⁻ w in A₁, rest a h (σ₁ w) ∂Q₀) ≤ 40 * Q₀ A₁ := by
    rw [← Measure.restrict_apply_univ (μ := Q₀) A₁,← lintegral_const]
    exact lintegral_mono fun w => rest_bound H.ha hw.power hw.step.1 (clipped_mem _ _ w).1
  have h₁ := (payment q hz hy hm hw L hc hf).trans
    (mul_le_mul_right (mul_le_mul_right he _) _)
  have hi := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  refine (ENNReal.toReal_mono (by finiteness) h₁).trans ?_
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal hf.1.le,measureReal_def,ENNReal.toReal_ofNat]
  exact le_of_eq (by ring)

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.payment
#print axioms StableHeat.Growth.Sampling.AtExit.cost_cap

