import checks.GapClock
import checks.GapFloor

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The first tilt on any deterministic time depending on the sampled
location and horizon. We work on the uncompleted product space. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}

open Laplace

def observedGap (X Y : Path Ω) (a z h : ℝ) (S : ℝ × ℝ → ℝ)
    (b : (ℝ × ℝ) × Ω) := G X Y a z h b.1.1 b.1.2 (S b.1) b.2

omit [IsProbabilityMeasure P] in
lemma observation_meas (H : Twin N μ η X Y u u') {S : ℝ × ℝ → ℝ}
    (hm : Measurable S) (hn : ∀ b ∈ rect, 0 ≤ S b) (z h) :
    AEMeasurable (observedGap X Y a z h S) (sample.prod P) := by
  obtain ⟨X',hx,hx'⟩ := version H.high
  obtain ⟨Y',hy,hy'⟩ := version H.low
  have ht : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.1) := measurable_fst.comp measurable_fst
  have he : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.2) := measurable_snd.comp measurable_fst
  have hs : Measurable (fun b : (ℝ × ℝ) × Ω => (b.2,S b.1)) :=
    measurable_snd.prodMk (hm.comp measurable_fst)
  have hi : Measurable (observedGap X' Y' a z h S) :=
    ((moving H.ha (hy.comp hs) (ht.add measurable_const) he (hm.comp measurable_fst)).sub
      (moving H.ha (hx.comp hs) (ht.add measurable_const) he (hm.comp measurable_fst))).div_const z
  refine hi.aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae rectangle,
    Measure.quasiMeasurePreserving_snd.ae (hx'.and hy')] with b hb hω
  simp only [observedGap,G,hω.1 _ (hn _ hb),hω.2 _ (hn _ hb)]

theorem joint_at (q : Share H z) (hh : 0 < h) (hc : 0 < normGap μ η a z h)
    {S : ℝ × ℝ → ℝ} (hs : ∀ b ∈ rect, S b ∈ Icc 0 b.1)
    {E : Set ((ℝ × ℝ) × Ω)} (hE : NullMeasurableSet E (sample.prod P))
    (he : ∀ b ∈ rect, MeasurableSet[ℱ (S b)] {w | (b,w) ∈ E}) :
    jointLaw P X Y μ η a z h E =
      ∫⁻ b, ENNReal.ofReal ((∫ w in {w | (b,w) ∈ E},
        observedGap X Y a z h S (b,w) ∂P) / normGap μ η a z h) ∂sample := by
  have hF := (((terminal_meas H z h).div_const (normGap μ η a z h)).ennreal_ofReal).indicator₀ hE
  rw [jointLaw,withDensity_apply₀ _ hE,← lintegral_indicator₀ hE,lintegral_prod _ hF]
  refine lintegral_congr_ae (rectangle.mono fun b hq => ?_)
  let B := {w | (b,w) ∈ E}
  have hB : MeasurableSet B := ℱ.le _ _ (he b hq)
  have ht : 0 ≤ b.1 := le_trans (by norm_num) hq.1.1
  have hu : ∀ᵐ w ∂P, 0 ≤ G X Y a z h b.1 b.2 b.1 w / normGap μ η a z h :=
    (bounds q hq.1.2 hh b.2).mono fun _ hw => div_nonneg (hw _ ⟨ht,le_rfl⟩).1 hc.le
  trans ∫⁻ w, B.indicator (fun w =>
    ENNReal.ofReal (G X Y a z h b.1 b.2 b.1 w / normGap μ η a z h)) w ∂P
  · refine lintegral_congr fun w => ?_
    by_cases hw : (b,w) ∈ E
    · rw [indicator_of_mem hw,indicator_of_mem (show w ∈ B from hw)]
      rfl
    rw [indicator_of_notMem hw,indicator_of_notMem (show w ∉ B from hw)]
  rw [lintegral_indicator hB,← ofReal_integral_eq_lintegral_ofReal
    ((Laplace.int H ht le_rfl hq.1.2 hh z b.2).div_const _).integrableOn
    (ae_restrict_of_ae hu),integral_div]
  have hv := Laplace.martingale H (hs b hq).1 (hs b hq).2 le_rfl hq.1.2 hh (he b hq) z b.2
  rw [show (∫ w in B, G X Y a z h b.1 b.2 b.1 w ∂P) =
    ∫ w in B, G X Y a z h b.1 b.2 (S b) w ∂P from hv]
  rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.observation_meas
#print axioms StableHeat.Growth.Sampling.joint_at

