import checks.MeasurableCost

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Measurable versions of all three processes in (4.13). -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}


structure Readable (X Y : Path Ω) (u u' : Density Ω) (a h d C : ℝ) : Prop where
  old : Measurable (Function.uncurry (yValue Y a h d))
  log : Measurable (Function.uncurry (lValue X Y a h C))
  cost : Measurable (Function.uncurry (jValue X Y u u' a h))

lemma Readable.work (hr : Readable X Y u u' a h d C) :
    Measurable (Function.uncurry (workRate X Y u u' a h d C)) :=
  (((measurable_const (a := (1:ℝ))).add hr.old).add hr.log).add hr.cost

omit [IsProbabilityMeasure P] in
lemma read_window (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hx : Measurable (fun z : Ω × ℝ => X z.2 z.1))
    (hy : Measurable (fun z : Ω × ℝ => Y z.2 z.1))
    (hu : Predictable ℱ u) (hv : Predictable ℱ u') (h : ℝ) :
    Readable X Y u u' a h d C := by
  have hf := (Both.F_bb ha).meas
  have hm : Measurable (Function.uncurry (testGap X Y a h)) :=
    (zoom_read hx hf a h).sub (zoom_read hy hf a h)
  have hg := (carrier_data ha hc).meas
  refine ⟨zoom_read hy (guard_data ha hd).meas a h,
    (((zoom_read hx hg a h).sub (zoom_read hy hg a h)).div hm).log,?_⟩
  let I := ((ℝ × ℝ) × Ω) × ℝ
  have ht : Measurable (Function.uncurry (oldTime (Ω := Ω) h)) := by
    unfold Function.uncurry oldTime age; fun_prop
  have hr : Measurable (Function.uncurry (remaining (Ω := Ω) h)) := by
    unfold Function.uncurry remaining oldTime age; fun_prop
  have hu' (v : Density Ω) (hs : Predictable ℱ v) :
      Measurable (Function.uncurry (fun b : I => v (oldTime h b.1 b.2) b.1.2)) :=
    hs.meas.comp (((ht.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd)
  have hV : Measurable (Function.uncurry (fun b : I =>
      infiniteTest a (remaining h b.1 b.2) b.1.1.2)) :=
    profile_meas ha (hr.comp measurable_fst)
      (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))) measurable_snd
  exact measurable_J hV (hu' u hu) (hu' u' hv) hm hr a

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Readable.work
#print axioms StableHeat.Growth.Sampling.read_window

