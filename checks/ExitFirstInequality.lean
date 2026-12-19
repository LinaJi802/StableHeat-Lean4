import checks.StoppedCenter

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


lemma stopped_R (q : Share H z) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R) (hw : Wide a h)
    (L : TiltInput P ℱ X Y u u' μ η a z h Z) :
    H₁ (event Mₜ K₀) ≤ 2 * ∫⁻ b, weight h σ₁ A₁ b ∂G₀ := by
  have hG := bounded H K₀
  have hA : MeasurableSet[hG.stop.measurableSpace] A₁ := hit_read H K₀
  have hM := weight_meas (hG.measurable.mono hG.stop.measurableSpace_le le_rfl)
    (hG.stop.measurableSpace_le _ hA) h
  rw [changedLaw,withDensity_apply _ (event_meas H _),← lintegral_indicator (event_meas H _),
    ← lintegral_const_mul 2 hM]
  refine lintegral_mono_ae ?_
  filter_upwards [L.regular,live_ae q hz hy hm hw] with b hr hl
  by_cases he : b ∈ event Mₜ K₀
  · have hh := (event_mem hl.inRect.1.2).mp he
    rw [indicator_of_mem he,weight,indicator_of_mem hh]
    have hu := hl.exact_weight hw hr hh.2
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hu
    exact hu
  rw [indicator_of_notMem he]
  exact bot_le

theorem first_bound (q : Share H z) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R) (hw : Wide a h)
    (L : TiltInput P ℱ X Y u u' μ η a z h Z) (hc : 0 < normGap μ η a z h) :
    H₁ (event Mₜ K₀) ≤ (2 * (ENNReal.ofReal (normGap μ η a z h))⁻¹) *
      ∫⁻ b, ∫⁻ w, bill X Y a z h σ₁ A₁ (b,w) ∂P ∂sample := by
  refine (stopped_R q hz hy hm hw L).trans ?_
  rw [optional_centers (A := A₁) q (bounded H _) (hit_read H _) hw.step.1 hc,mul_assoc]

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.stopped_R
#print axioms StableHeat.Growth.Sampling.AtExit.first_bound

