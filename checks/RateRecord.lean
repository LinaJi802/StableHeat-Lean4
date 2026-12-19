import checks.RateIntegrals
import checks.WindowVersion

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
variable {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}

omit [IsProbabilityMeasure P] in
theorem record_read (ha : a ∈ Ioo (1:ℝ) 2)
    (hx : Measurable (fun z : Ω × ℝ => X z.2 z.1))
    (hy : Measurable (fun z : Ω × ℝ => Y z.2 z.1))
    (hu : Predictable ℱ u) (hv : Predictable ℱ u') (h z : ℝ) (Z : (ℝ × ℝ) × Ω → ℝ → ℝ) :
    RateRead (fun q : ((ℝ × ℝ) × Ω) × ℝ => (record X Y u u' a z h Z q.1).P q.2) := by
  have hf := (Both.F_bb ha).meas
  have hm : Measurable (Function.uncurry (testGap X Y a h)) :=
    (zoom_read hx hf a h).sub (zoom_read hy hf a h)
  let I := ((ℝ × ℝ) × Ω) × ℝ
  have ht : Measurable (Function.uncurry (oldTime (Ω := Ω) h)) := by
    unfold Function.uncurry oldTime age; fun_prop
  have hr : Measurable (Function.uncurry (remaining (Ω := Ω) h)) := by
    unfold Function.uncurry remaining oldTime age; fun_prop
  have hu' (v : Density Ω) (hs : Predictable ℱ v) :
      Measurable (Function.uncurry (fun b : I => v (oldTime h b.1 b.2) b.1.2)) :=
    hs.meas.comp (((ht.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd)
  exact rates_read ha (hu' _ hu) (hu' _ hv) hm hr (measurable_snd.comp (measurable_fst.comp measurable_fst))

omit m in
lemma agrees.rates {X' Y' : Path Ω} (hw : Wide a h) {b : (ℝ × ℝ) × Ω} (hb : b.1 ∈ Laplace.rect)
    (ha : agrees X Y X' Y' b.2) (ht : t ∈ Icc 0 (spanTime h b.1.1)) (u u' z Z) :
    (record X' Y' u u' a z h Z b).P t = (record X Y u u' a z h Z b).P t := by
  have hs := (hw.actual hb.1 ht).1.1
  simp only [record,testGap,ha.1 _ hs,ha.2 _ hs]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.record_read
#print axioms StableHeat.Growth.Sampling.agrees.rates

