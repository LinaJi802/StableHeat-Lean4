import checks.MeasurableWindow

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Simultaneous versions on the full random horizon, suitable for
taking the time integrals at all smaller endpoints. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}

variable {X' Y' : Path Ω}

def agrees (X Y X' Y' : Path Ω) (w : Ω) :=
  (∀ r ≥ 0, X' r w = X r w) ∧ ∀ r ≥ 0, Y' r w = Y r w

omit [IsProbabilityMeasure P] in
lemma window_versions (H : Twin N μ η X Y u u') (hd : 0 ≤ d) (hc : 0 ≤ C) (h) :
    ∃ X' Y', Readable X' Y' u u' a h d C ∧ ∀ᵐ w ∂P, agrees X Y X' Y' w := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy,hy'⟩ := Laplace.version H.low
  exact ⟨X',Y',read_window H.ha hd hc hx hy H.high.predictable H.low.predictable h,hx'.and hy'⟩

omit m in
lemma agrees.at_time (hw : Wide a h) {b : (ℝ × ℝ) × Ω} (hb : b.1 ∈ Laplace.rect)
    (ha : agrees X Y X' Y' b.2) (ht : t ∈ Icc 0 (spanTime h b.1.1)) (d C u u') :
    yValue Y' a h d b t = yValue Y a h d b t ∧
      lValue X' Y' a h C b t = lValue X Y a h C b t ∧
      jValue X' Y' u u' a h b t = jValue X Y u u' a h b t := by
  have hs := (hw.actual hb.1 ht).1.1
  simp only [yValue,lValue,jValue,piValue,testGap,oldTime,ha.1 _ hs,ha.2 _ hs,and_self]

structure PathMeas (Y L j : ℝ → ℝ) (T : ℝ) : Prop where
  old : AEStronglyMeasurable Y (volume.restrict (Ioc 0 T))
  log : AEStronglyMeasurable L (volume.restrict (Ioc 0 T))
  cost : AEStronglyMeasurable j (volume.restrict (Ioc 0 T))

lemma Readable.on_path (hr : Readable X' Y' u u' a h d C) (hw : Wide a h)
    {b : (ℝ × ℝ) × Ω} (hb : b.1 ∈ Laplace.rect) (ha : agrees X Y X' Y' b.2)
    (ht : T ≤ spanTime h b.1.1) :
    PathMeas (yValue Y a h d b) (lValue X Y a h C b) (jValue X Y u u' a h b) T := by
  have hv : Measurable (fun t : ℝ => (b,t)) := measurable_const.prodMk measurable_id
  have hs := (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) T)
    measurableSet_Ioc).mono fun t h =>
      ha.at_time hw hb (t := t) ⟨h.1.le,h.2.trans ht⟩ d C u u'
  exact ⟨(hr.old.comp hv).aestronglyMeasurable.congr (hs.mono fun _ h => h.1),
    (hr.log.comp hv).aestronglyMeasurable.congr (hs.mono fun _ h => h.2.1),
    (hr.cost.comp hv).aestronglyMeasurable.congr (hs.mono fun _ h => h.2.2)⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.window_versions
#print axioms StableHeat.Growth.Sampling.agrees.at_time
#print axioms StableHeat.Growth.Sampling.Readable.on_path

