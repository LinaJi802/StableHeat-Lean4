import checks.WeightSampling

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


def reached (D : ℝ → Ω → ℝ) (c : ℝ) : Set Ω := {w | SourceStop.first D c w ≤ ↑(1:ℝ)}
def event (D : ℝ → Ω → ℝ) (c : ℝ) : Set ((ℝ × ℝ) × Ω) :=
  {q | SourceStop.first D c q.2 ≤ ↑q.1.1}
local notation "K₀" => exp (√(ell h)) * z
local notation "σ₁" => clipped (capital X Y) (exp (√(ell h))*z)
local notation "A₁" => reached (capital X Y) (exp (√(ell h))*z)


lemma optional_centers (q : Share H z) (Hτ : Bounded ℱ τ)
    (hA : MeasurableSet[Hτ.stop.measurableSpace] A) (hh : 0 < h)
    (hc : 0 < normGap μ η a z h) :
    (∫⁻ b, weight h τ A b ∂G₀) = (ENNReal.ofReal (normGap μ η a z h))⁻¹ *
      ∫⁻ b, ∫⁻ w, bill X Y a z h τ A (b,w) ∂P ∂sample := by
  have h₁ := ((terminal_meas H z h).div_const (normGap μ η a z h)).ennreal_ofReal
  have h₂ := (weight_meas (Hτ.measurable.mono Hτ.stop.measurableSpace_le le_rfl)
    (Hτ.stop.measurableSpace_le _ hA) h).aemeasurable (μ := sample.prod P)
  rw [jointLaw,lintegral_withDensity_eq_lintegral_mul₀ h₁ h₂,
    lintegral_prod _ (h₁.mul h₂),← lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')]
  exact lintegral_congr_ae (rectangle.mono (section_eq q Hτ hA hh hc))

omit [IsProbabilityMeasure P] in
lemma event_meas (H : Twin N μ η X Y u u') (c) :
    MeasurableSet (event Mₜ c) := by
  have he := (stopping H c).measurable.mono (stopping H c).measurableSpace_le le_rfl
  exact measurableSet_le (he.comp measurable_snd)
    (measurable_fst.comp measurable_fst).withTop_coe

omit m in
lemma event_mem {D : ℝ → Ω → ℝ} {b : (ℝ × ℝ) × Ω} (hb : b.1.1 ≤ 1) :
    b ∈ event D c ↔ b ∈ test (clipped D c) (reached D c) := by
  change SourceStop.first D c b.2 ≤ ↑b.1.1 ↔ SourceStop.first D c b.2 ≤ ↑(1:ℝ) ∧ clipped D c b.2 ≤ b.1.1
  have hi : (↑(clipped D c b.2) : WithTop ℝ) ≤ ↑b.1.1 ↔ clipped D c b.2 ≤ b.1.1 := WithTop.coe_le_coe
  rw [← hi,clipped_val]
  exact ⟨fun he => ⟨he.trans (WithTop.coe_le_coe.mpr hb),(min_le_left ..).trans he⟩,
    fun ⟨he,h⟩ => by rwa [min_eq_left he] at h⟩

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.optional_centers
#print axioms StableHeat.Growth.Sampling.AtExit.event_meas
#print axioms StableHeat.Growth.Sampling.AtExit.event_mem

