import checks.CenterTimeBound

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


omit [IsProbabilityMeasure P] in
lemma path_bound (q : Share H z) (Hτ : Bounded ℱ τ) (hh : 0 < h)
    (hc : Envelope a C) (A : Set Ω) :
    ∀ᵐ w ∂P, (∫⁻ b, bill X Y a z h τ A (b,w) ∂sample) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (Mₜ (τ w) w / z) *
        A.indicator (fun w => rest a h (τ w)) w) := by
  filter_upwards [H.order] with w hw
  simp_rw [bill_formula]
  by_cases he : w ∈ A
  · simp only [indicator_of_mem he,← mul_assoc]
    exact center_time H.ha hh q.positive hc (hw _ (Hτ.mem w)) _
  simp only [indicator_of_notMem he,lintegral_zero,mul_zero,le_refl]

lemma rest_measured (q : Share H z) (Hτ : Bounded ℱ τ)
    (hA : MeasurableSet[Hτ.stop.measurableSpace] A) (h : ℝ) :
    (∫⁻ w in A, rest a h (τ w) ∂Q₀) =
      ∫⁻ w, ENNReal.ofReal (Mₜ (τ w) w / z) * A.indicator (fun w => rest a h (τ w)) w ∂P := by
  have he : ∀ᵐ w ∂P, 0 ≤ Mₜ 1 w ∧ 0 ≤ Mₜ (τ w) w := by
    filter_upwards [H.order] with w hw
    exact ⟨sub_nonneg.mpr (mass_le (hw 1 ⟨zero_le_one,le_rfl⟩)),
      sub_nonneg.mpr (mass_le (hw _ (Hτ.mem w)))⟩
  rw [← lintegral_indicator (Hτ.stop.measurableSpace_le _ hA)]
  exact (endpoint q).transfer Hτ q.positive he
    (((rest_meas a h).comp Hτ.measurable).indicator hA)

theorem second_bound (q : Share H z) (Hτ : Bounded ℱ τ)
    (hA : MeasurableSet[Hτ.stop.measurableSpace] A) (hh : 0 < h) (hc : Envelope a C) :
    (∫⁻ b, ∫⁻ w, bill X Y a z h τ A (b,w) ∂P ∂sample) ≤
      ENNReal.ofReal C * ∫⁻ w in A, rest a h (τ w) ∂Q₀ := by
  have hm := bill_meas H Hτ hA z h
  rw [← lintegral_prod _ hm,lintegral_prod_symm _ hm,rest_measured q Hτ hA h,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (path_bound q Hτ hh hc A)

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.path_bound
#print axioms StableHeat.Growth.Sampling.AtExit.rest_measured
#print axioms StableHeat.Growth.Sampling.AtExit.second_bound

