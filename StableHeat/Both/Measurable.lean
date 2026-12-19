import StableHeat.Both.Estimate

/-! Measurability of the truncated energy and the original spatial
weight specialization of Lemma 2.9. -/
noncomputable section
namespace StableHeat.Both
open Set Real Filter Topology MeasureTheory SPDE Geometric Bands Jump
open scoped ENNReal
variable {a τ ξ k : ℝ} {S : Type*} [MeasurableSpace S] {f g : S → ℝ → ℝ}

lemma mbar (hf : Measurable (Function.uncurry f)) : Measurable (fun s => bar (f s)) :=
  mpair hf (mconst K1_meas)
lemma msum (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun s => sum (f s) (g s)) := (mbar hf).add (mbar hg)
lemma mdiff (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun s => difference (f s) (g s)) := (mbar hf).sub (mbar hg)

lemma mkeep (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    MeasurableSet {z : S × ℝ | keep (f z.1) (g z.1) z.2} := by
  have hd : Measurable (fun z : S × ℝ => difference (f z.1) (g z.1)) :=
    (mdiff hf hg).comp measurable_fst
  exact (measurableSet_lt (continuous_abs.measurable.comp hd)
    (((msum hf hg).comp measurable_fst).div_const 2)).union
      (measurableSet_le (hd.mul (hf.sub hg)) measurable_const)

lemma menergy (a) (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : S × ℝ => energy a (f z.1) (g z.1) z.2) := by
  classical
  exact Measurable.ite (mkeep hf hg)
    (((K1_meas.comp measurable_snd).pow_const a).mul
      ((continuous_abs.measurable.comp ((hf.pow_const (1/a)).sub (hg.pow_const (1/a)))).pow_const a))
    measurable_const

lemma mWj (a) (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z => Wj a (f z) (g z)) :=
  ((msum hf hg).pow_const _).mul (menergy a hf hg).stronglyMeasurable.integral_prod_right'.measurable

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

lemma mrestricted (a k) (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    {w : S → Site Ω} {h : S → ℝ} (hw : Measurable w) (hh : Measurable h) :
    Measurable (fun s => restricted a k (h s) u v (w s)) :=
  below_meas (msum (mprofile a hu hh hw) (mprofile a hv hh hw))
    (mWj a (mprofile a hu hh hw) (mprofile a hv hh hw)) _

/-- Lemma 2.9. The estimate holds at every positive heat time here. -/
theorem both (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hτ : 0 < τ) (T : ℝ) (hk : 1 ≤ k) (hξ : 0 < ξ) :
    ∃ C > 0, ∀ h > 0, ENNReal.ofReal (h^(-Rr a)) *
      (∫⁻ w, ENNReal.ofReal (restricted a k h u v w) ∂zone spatialWeight P τ T)
        ≤ ENNReal.ofReal ξ + ENNReal.ofReal C * I spatialWeight P τ T E u v h :=
  averaged _ T hx hy ha E hτ hk hξ

end StableHeat.Both
