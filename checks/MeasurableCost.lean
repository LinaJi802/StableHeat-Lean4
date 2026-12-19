import checks.ActiveDrifts

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Joint measurability of the mark cost and of the time-dependent
observations. This will allow Fatou and product integration for the
actual stopped functional. -/
variable {I : Type*} [MeasurableSpace I]

lemma measurable_rate {V f g : I → ℝ → ℝ} {D : I → ℝ}
    (hV : Measurable (Function.uncurry V)) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hd : Measurable D) (a) :
    Measurable (fun q : I × ℝ => rate a (D q.1) (V q.1) (f q.1) (g q.1) q.2) := by
  have hv : Measurable (fun q : I × ℝ => bg a (V q.1) (g q.1) q.2) := by
    unfold bg base root
    unfold Function.uncurry at *
    fun_prop
  have hx : Measurable (fun q : I × ℝ => dx a (V q.1) (f q.1) (g q.1) q.2) := by
    unfold dx offset root
    unfold Function.uncurry at *
    fun_prop
  have hm : Measurable (fun q : (I × ℝ) × ℝ =>
      density (D q.1.1) (bg a (V q.1.1) (g q.1.1) q.1.2)
        (dx a (V q.1.1) (f q.1.1) (g q.1.1) q.1.2) q.2) := by
    have hb : Measurable (fun q : (I × ℝ) × ℝ => bg a (V q.1.1) (g q.1.1) q.1.2) :=
      hv.comp measurable_fst
    have he : Measurable (fun q : (I × ℝ) × ℝ => dx a (V q.1.1) (f q.1.1) (g q.1.1) q.1.2) :=
      hx.comp measurable_fst
    unfold density quadratic boost
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := nu a)).measurable

lemma measurable_J {V f g : I → ℝ → ℝ} {D r : I → ℝ}
    (hV : Measurable (Function.uncurry V)) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hd : Measurable D) (hr : Measurable r) (a) :
    Measurable (fun q => J a (D q) (r q) (V q) (f q) (g q)) :=
  hr.mul ((measurable_rate hV hf hg hd a).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

def zoomRead {Ω : Type*} (Y : Path Ω) (a h : ℝ) (φ : ℝ → ℝ)
    (b : (ℝ × ℝ) × Ω) (t : ℝ) :=
  eval (Y (oldTime h b t) b.2) (zoom a (remaining h b t) b.1.2 φ)

lemma zoom_read {Ω : Type*} [MeasurableSpace Ω] {Y : Path Ω}
    (hy : Measurable (fun z : Ω × ℝ => Y z.2 z.1))
    (hf : Measurable f) (a h) :
    Measurable (Function.uncurry (zoomRead Y a h f)) := by
  have ht : Measurable (Function.uncurry (oldTime (Ω := Ω) h)) := by
    unfold Function.uncurry oldTime age; fun_prop
  have hr : Measurable (Function.uncurry (remaining (Ω := Ω) h)) := by
    unfold Function.uncurry remaining oldTime age; fun_prop
  exact zoom_meas (hy.comp ((measurable_snd.comp measurable_fst).prodMk ht)) hr
    (measurable_snd.comp (measurable_fst.comp measurable_fst)) hf a

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.measurable_rate
#print axioms StableHeat.Growth.Sampling.measurable_J
#print axioms StableHeat.Growth.Sampling.zoom_read

