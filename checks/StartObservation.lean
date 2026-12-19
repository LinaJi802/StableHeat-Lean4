import checks.MeasureRatio

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Past measurability for the initial spatial moment. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}

open Laplace

lemma zoom_meas {I : Type*} [MeasurableSpace I] {U : I → State} {T x : I → ℝ}
    {φ : ℝ → ℝ} (hu : Measurable U) (ht : Measurable T) (hx : Measurable x)
    (hf : Measurable φ) (a) :
    Measurable (fun i => eval (U i) (zoom a (T i) (x i) φ)) := by
  refine Physical.param_eval hu (f := fun i => zoom a (T i) (x i) φ) ?_
  unfold Function.uncurry zoom coord
  fun_prop

omit [IsProbabilityMeasure P] in
lemma start_meas (H : Twin N μ η X Y u u') (hw : Wide a h) (hc : 0 ≤ C) :
    AEMeasurable (startPi X Y a h C) (sample.prod P) := by
  obtain ⟨X',hx,hx'⟩ := version H.high
  obtain ⟨Y',hy,hy'⟩ := version H.low
  have ht : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.1) := measurable_fst.comp measurable_fst
  have he : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.2) := measurable_snd.comp measurable_fst
  have hm : Measurable (halfTime h) := by unfold halfTime age; fun_prop
  have hs : Measurable (fun b : (ℝ × ℝ) × Ω => (b.2,halfTime h b.1)) :=
    measurable_snd.prodMk (hm.comp measurable_fst)
  have hr := (ht.add (measurable_const (a := h))).sub (hm.comp measurable_fst)
  have hφ := (carrier_data H.ha hc).meas
  have hF := (Both.F_bb H.ha).meas
  have hi : Measurable (startPi X' Y' a h C) :=
    ((zoom_meas (hx.comp hs) hr he hφ a).sub (zoom_meas (hy.comp hs) hr he hφ a)).div
    ((zoom_meas (hx.comp hs) hr he hF a).sub (zoom_meas (hy.comp hs) hr he hF a))
  refine hi.aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae rectangle,
    Measure.quasiMeasurePreserving_snd.ae (hx'.and hy')] with b hb hω
  have hn := (hw.half_in _ hb).1
  simp only [startPi,piValue,testGap,halfTime] at hn ⊢
  rw [hω.1 _ hn,hω.2 _ hn]

omit [IsProbabilityMeasure P] in
lemma start_past (H : Twin N μ η X Y u u') (hw : Wide a h) (hc : 0 ≤ C)
    (b : ℝ × ℝ) (hb : b ∈ rect) :
    Measurable[ℱ (halfTime h b)] (fun w => startPi X Y a h C (b,w)) := by
  have hs := (hw.half_in b hb).1
  have hr : 0 < b.1+h-halfTime h b := by linarith [(hw.half_in b hb).2,hw.step.1]
  have hφ := SPDE.eval_meas (zoom_bb (carrier_data H.ha hc).toBB a (b.1+h-halfTime h b) b.2)
  have hF := SPDE.eval_meas (infinite_data H.ha hr b.2).toBB
  have hx := H.high.adapted _ hs
  have hy := H.low.adapted _ hs
  exact ((hφ.comp hx).sub (hφ.comp hy)).div ((hF.comp hx).sub (hF.comp hy))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.zoom_meas
#print axioms StableHeat.Growth.Sampling.start_meas
#print axioms StableHeat.Growth.Sampling.start_past

