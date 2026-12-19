import checks.StartObservation

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Disintegration at the initial time of the second tilt. The time
depends on the observation point. No boundedness of the observation
is needed in the nonnegative integral formula. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
variable {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "S₁" => record X Y u u' a z h Z
local notation "F₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z


open Laplace

def halfWeight (X Y : Path Ω) (μ η : State) (a z h : ℝ) (b : (ℝ × ℝ) × Ω) :=
  ENNReal.ofReal (observedGap X Y a z h (halfTime h) b / normGap μ η a z h)

local notation "W₀" => halfWeight X Y μ η a z h

omit [IsProbabilityMeasure P] in
lemma half_meas (H : Twin N μ η X Y u u') (hw : Wide a h) (z) :
    AEMeasurable (halfWeight X Y μ η a z h) (sample.prod P) := by
  have hm : Measurable (halfTime h) := by unfold halfTime age; fun_prop
  exact ((observation_meas H hm (fun b hb => (hw.half_in b hb).1) z h).div_const _).ennreal_ofReal

theorem half_event (q : Share H z) (hw : Wide a h) (hc : 0 < normGap μ η a z h)
    {E : Set ((ℝ × ℝ) × Ω)} (hE : NullMeasurableSet E (sample.prod P))
    (he : ∀ b ∈ rect, MeasurableSet[ℱ (halfTime h b)] {w | (b,w) ∈ E}) :
    G₀ E = (sample.prod P).withDensity W₀ E := by
  rw [joint_at q hw.step.1 hc hw.half_in hE he,withDensity_apply₀ _ hE,
    ← lintegral_indicator₀ hE,lintegral_prod _ ((half_meas H hw z).indicator₀ hE)]
  refine lintegral_congr_ae (rectangle.mono fun b hq => ?_)
  let B := {w | (b,w) ∈ E}
  have hB : MeasurableSet B := ℱ.le _ _ (he b hq)
  have hs := hw.half_in b hq
  have hu : ∀ᵐ w ∂P, 0 ≤ observedGap X Y a z h (halfTime h) (b,w) / normGap μ η a z h :=
    (bounds q hq.1.2 hw.step.1 b.2).mono fun _ hw => div_nonneg (hw _ hs).1 hc.le
  symm
  trans ∫⁻ w, B.indicator (fun w => W₀ (b,w)) w ∂P
  · refine lintegral_congr fun w => ?_
    by_cases hw : (b,w) ∈ E
    · rw [indicator_of_mem hw,indicator_of_mem (show w ∈ B from hw)]
    rw [indicator_of_notMem hw,indicator_of_notMem (show w ∉ B from hw)]
  rw [lintegral_indicator hB]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((Laplace.int H hs.1 hs.2 hq.1.2 hw.step.1 z b.2).div_const (normGap μ η a z h)).integrableOn
    (ae_restrict_of_ae hu)).symm.trans (by rw [integral_div]; rfl)

omit [IsProbabilityMeasure P] in
lemma changed_ac (P : Measure Ω) (X Y : Path Ω) (u u' : Density Ω) (μ η : State) (a z h Z) :
    changedLaw P X Y u u' μ η a z h Z ≪ sample.prod P :=
  (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)

theorem TiltInput.half_integral (J₁ : TiltInput P ℱ X Y u u' μ η a z h Z)
    (q : Share H z) (hw : Wide a h) (hc : 0 < normGap μ η a z h)
    {F : (ℝ × ℝ) × Ω → ℝ} (hf : AEMeasurable F (sample.prod P))
    (he : ∀ b ∈ rect, Measurable[ℱ (halfTime h b)] (fun w => F (b,w))) :
    (∫⁻ b, ENNReal.ofReal (F b) ∂H₁) =
      ∫⁻ b, W₀ b * ENNReal.ofReal (F b) ∂sample.prod P := by
  let Q := (sample.prod P).withDensity W₀
  have hx : AEMeasurable F H₁ := hf.mono_ac (changed_ac _ _ _ _ _ _ _ _ _ _ _)
  have hy : AEMeasurable F Q := hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : (H₁).map F = Q.map F := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply_of_aemeasurable hx hs,Measure.map_apply_of_aemeasurable hy hs,
      J₁.past _ (hf.nullMeasurableSet_preimage hs) (fun b hb => he b hb hs)]
    exact half_event q hw hc (hf.nullMeasurableSet_preimage hs) (fun b hb => he b hb hs)
  have hm : Measurable ENNReal.ofReal := by fun_prop
  rw [← lintegral_map' hm.aemeasurable hx,hmap,lintegral_map' hm.aemeasurable hy]
  exact lintegral_withDensity_eq_lintegral_mul₀ (half_meas H hw z) hf.ennreal_ofReal

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.half_event
#print axioms StableHeat.Growth.Sampling.changed_ac
#print axioms StableHeat.Growth.Sampling.TiltInput.half_integral

