import checks.UniformPriceLemma

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

lemma mshiftPrice (hu : Predictable ℱ u) (hv : Predictable ℱ v) (ε T a) :
    Measurable (Function.uncurry (shiftPrice q ε T P a u v)) :=
  (mIncome_var q hu hv ε T a (measurable_snd.comp measurable_fst)
    (measurable_fst.comp measurable_fst) measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

/-- The same majorant works on the entire open-left heat interval
and for all offsets, including the unshifted jump rate. -/
theorem shiftPrice_rectangle (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : t ≤ T) (he : 0 ≤ ε) :
    let M := (volume.restrict (Ioc s t)).prod (volume.restrict (Ioc (0:ℝ) 1))
    Integrable (Function.uncurry (shiftPrice q ε T P a u v)) M ∧
    ∀ᵐ p ∂M, ∀ δ ≥ (0:ℝ), |shiftPrice q δ T P a u v p.1 p.2| ≤ priceCap q a T μ * heatPow a p.2 := by
  have hu := Measure.ae_ae_of_ae_prod (time_slices hx hs t)
  have hv := Measure.ae_ae_of_ae_prod (time_slices hy hs t)
  have hm := mshiftPrice (P := P) q hx.predictable hy.predictable ε T a
  dsimp only
  refine (fun H => And.intro ?_ H) ?_
  · exact (((heatPow_int ha zero_le_one).const_mul (priceCap q a T μ)).comp_snd _).mono'
      hm.aestronglyMeasurable (H.mono fun p hp => hp ε he)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hu.and hv),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hw hr δ hδ
    exact price_estimate q hx hy ha (hs.trans hw.1.le) hp.1 hp.2 hr.1
      (add_le_add (hw.2.trans ht) hr.2) hδ

theorem flux_down_to_zero (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (T) :
    IntegrableOn (flux q τ T P a u v) (Ioc 0 1) := by
  have hi := (shiftPrice_rectangle q hx hy ha hτ (le_refl T) (le_refl 0)).1.integral_prod_right
  simp only [Function.uncurry,shiftPrice_zero] at hi
  exact hi

end StableHeat.Physical

#print axioms StableHeat.Physical.mshiftPrice
#print axioms StableHeat.Physical.shiftPrice_rectangle
#print axioms StableHeat.Physical.flux_down_to_zero

