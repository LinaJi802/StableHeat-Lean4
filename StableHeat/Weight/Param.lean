import StableHeat.Weight.Gap
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Joint measurability of finite-measure evaluations and endpoint
expectations. Cut off the mass, apply the finite-kernel theorem and use
eventual equality for each parameter. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory ProbabilityTheory SPDE Heat Bands Jump
open scoped ENNReal
variable {S : Type*} [MeasurableSpace S] {μ : S → State} {f : S → ℝ → ℝ} {h x : S → ℝ}

lemma param_eval (hm : Measurable μ) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun s => eval (μ s) (f s)) := by
  have hu : Measurable (fun s => (μ s : Measure ℝ)) := measurable_subtypeVal.comp hm
  let k (n : ℕ) : Kernel S ℝ :=
    ⟨fun s => if (μ s : Measure ℝ) univ ≤ n then (μ s : Measure ℝ) else 0,
      Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hu)
        measurable_const) hu measurable_const⟩
  have hi (n) : IsFiniteKernel (k n) := by
    refine ⟨n,by finiteness,fun s => ?_⟩
    change (if (μ s : Measure ℝ) univ ≤ n then (μ s : Measure ℝ) else 0) univ ≤ n
    split
    · assumption
    · simp
  refine measurable_of_tendsto_metrizable (f := fun n s => ∫ y, f s y ∂k n s)
    (fun n => ?_) (tendsto_pi_nhds.mpr fun s => ?_)
  · let _ := hi n
    exact (hf.stronglyMeasurable.integral_kernel_prod_right (κ := k n)).measurable
  · obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (measure_ne_top (μ s : Measure ℝ) univ)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm'
    have he : k m s = (μ s : Measure ℝ) := ite_eq_left (hn.le.trans (by exact_mod_cast hm'))
    rw [he]; rfl

lemma mM (hm : Measurable μ) (hh : Measurable h) (hx : Measurable x) :
    Measurable (fun s => M (h s) (x s) (μ s)) := by
  exact param_eval hm (by
    change Measurable (fun p : S × ℝ => heatTest (h p.1) (x p.1) p.2)
    unfold heatTest K; fun_prop)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {η : State} (q : Tune)

omit [IsProbabilityMeasure P] in
lemma mendpoint (ha : Solution N₀ η X u) (hb : Solution N₀ η Y v) (hs : 0 ≤ s)
    (hh : Measurable h) (hx : Measurable x) {w : S → Ω} (hw : Measurable w) :
    Measurable (fun i => endpoint q X Y s (h i) (x i) (w i)) := by
  have hu := mM (((ha.adapted s hs).mono (ℱ.le _) le_rfl).comp hw) hh hx
  have hv := mM (((hb.adapted s hs).mono (ℱ.le _) le_rfl).comp hw) hh hx
  exact q.mφ (hu.sub hv) (hu.add hv)

lemma mreward (ha : Solution N₀ η X u) (hb : Solution N₀ η Y v) (hs : 0 ≤ s)
    (hh : Measurable h) (hx : Measurable x) :
    Measurable (fun i => reward q P X Y s (h i) (x i)) :=
  (mendpoint q ha hb hs (hh.comp measurable_fst) (hx.comp measurable_fst)
    measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

lemma mrate (P : Measure Ω) [IsProbabilityMeasure P] (a) (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    {r : S → ℝ} (hr : Measurable r) (hh : Measurable h) (hx : Measurable x) :
    Measurable (fun i => rate q P a u v (r i) (h i) (x i)) :=
  (q.mJ a (hh.comp measurable_fst) (hx.comp measurable_fst)
    (Geometric.mdensity hu (hr.comp measurable_fst) measurable_snd)
    (Geometric.mdensity hv (hr.comp measurable_fst) measurable_snd)
    ).stronglyMeasurable.integral_prod_right'.measurable

end StableHeat.Physical
