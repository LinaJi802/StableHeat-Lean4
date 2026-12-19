import StableHeat.Weight.Transport

/-! Density-time versions of the initial value, smoothed value and gap.
The stochastic solution at a fixed endpoint is always evaluated as a
measure. Only the time integral is changed to density representatives. -/
noncomputable section
namespace StableHeat
open Set Real Filter Topology MeasureTheory SPDE Bands Jump

lemma Budget.prod_int {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ν : Measure V} [SFinite ν] {F : U × V → ℝ} {f : U → ℝ}
    (hm : Measurable F) (hi : Integrable f μ) (h : ∀ᵐ u ∂μ, Budget ν (fun v => F (u,v)) (f u)) :
    Integrable F (μ.prod ν) := by
  have hn : 0 ≤ᵐ[μ.prod ν] F := (Measure.ae_prod_iff_ae_ae
    (measurableSet_le measurable_const hm)).mpr (h.mono fun _ hu => hu.nn)
  exact (Budget.prod hm hn (f := f) (b := ∫ u, f u ∂μ) ⟨h.mono fun _ hu => hu.pos,hi,le_rfl⟩ h).int

namespace Physical
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a τ T h : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

abbrev band (P : Measure Ω) (τ T : ℝ) := (volume.restrict (Ioc τ T)).prod P
def raw (T : ℝ) (u v : Density Ω) (z : ℝ × Ω) := initial q T z.1 (u z.1 z.2) (v z.1 z.2)
def layer (T h : ℝ) (u v : Density Ω) (z : ℝ × Ω) := smooth q T z.1 h (u z.1 z.2) (v z.1 z.2)
def spaceGap (T h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  ratio T (w.2.1+h) w.1 * gap q h w.1 (localDensity u w) (localDensity v w)
def totals (u v : Density Ω) (z : ℝ × Ω) := SPDE.total (u z.1 z.2) + SPDE.total (v z.1 z.2)

lemma totals_int (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ) (T) :
    Integrable (totals u v) (band P τ T) :=
  Integrable.swap (Dynkin.totals_int hx hy hτ T)

lemma band_time (P : Measure Ω) [IsProbabilityMeasure P] (τ T) :
    ∀ᵐ z ∂band P τ T, z.1 ∈ Ioc τ T := Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)

lemma mvalue {S : Type*} [MeasurableSpace S] {f g : S → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun s => value q (f s) (g s)) :=
  q.mφ (hf.sub hg) (hf.add hg)

lemma mraw (hu : Predictable ℱ u) (hv : Predictable ℱ v) (T) :
    Measurable (raw q T u v) :=
  ((mratio T (measurable_fst.comp measurable_fst) measurable_snd).mul
    (q.mφ (hu.meas.sub hv.meas) (hu.meas.add hv.meas))).stronglyMeasurable.integral_prod_right'.measurable

lemma mlayer (hu : Predictable ℱ u) (hv : Predictable ℱ v) (T h) :
    Measurable (layer q T h u v) := by
  have hf := Geometric.mdensity hu (measurable_fst.comp (measurable_fst (β := ℝ)))
    (measurable_snd.comp measurable_fst)
  have hg := Geometric.mdensity hv (measurable_fst.comp (measurable_fst (β := ℝ)))
    (measurable_snd.comp measurable_fst)
  have h₁ := mav hf measurable_snd (measurable_const (a := h))
  have h₂ := mav hg measurable_snd (measurable_const (a := h))
  exact ((mratio T ((measurable_fst.comp measurable_fst).add_const h) measurable_snd).mul
    (q.mφ (h₁.sub h₂) (h₁.add h₂))).stronglyMeasurable.integral_prod_right'.measurable

lemma mspaceGap (hu : Predictable ℱ u) (hv : Predictable ℱ v) (T h) :
    Measurable (spaceGap q T h u v) :=
  (mratio T ((measurable_fst.comp measurable_snd).add_const h) measurable_fst).mul
    ((mav (mvalue q (Geometric.mdensity hu (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)) (Geometric.mdensity hv (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd))) measurable_fst measurable_const).sub
      (q.mφ (mD hu hv measurable_id' measurable_const) (mA hu hv measurable_id' measurable_const)))

lemma raw_int (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ) (T) :
    Integrable (raw q T u v) (band P τ T) := by
  refine (totals_int hx hy hτ T).mono' (mraw q hx.predictable hy.predictable T).aestronglyMeasurable ?_
  filter_upwards [time_slices hx hτ T,time_slices hy hτ T] with z hf hg
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ raw q T u v z from initial_nn _ _ _ _ _)]
  exact (initial_budget q T z.1 hf.slice hg.slice).le

lemma layer_int (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ)
    (hh : h ∈ Ioc (0:ℝ) 1) (T) : Integrable (layer q T h u v) (band P τ T) := by
  refine (raw_int q hx hy hτ T).mono' (mlayer q hx.predictable hy.predictable T h).aestronglyMeasurable ?_
  filter_upwards [time_slices hx hτ T,time_slices hy hτ T,band_time P τ T] with z hf hg ht
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ layer q T h u v z from smooth_nn _ _ _ _ _ _)]
  exact sub_nonneg.mp (fall_nn q hh.1 (add_le_add ht.2 hh.2) hf.slice hg.slice)

lemma spaceGap_int (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ)
    (hh : h ∈ Ioc (0:ℝ) 1) (T) : Integrable (spaceGap q T h u v) (zone spatialWeight P τ T) := by
  have hm := (mspaceGap q hx.predictable hy.predictable T h).comp measurable_swap
  have hi := totals_int hx hy hτ T
  have hk : Integrable (spaceGap q T h u v ∘ Prod.swap) ((band P τ T).prod spatialWeight) := by
    apply Budget.prod_int hm hi
    filter_upwards [time_slices hx hτ T,time_slices hy hτ T,band_time P τ T] with z hf hg ht
    simp only [Function.comp_apply,Prod.swap_prod_mk,spaceGap,localDensity,totals]
    exact fall_budget q (s := z.1) (T := T) hh.1 (add_le_add ht.2 hh.2) hf.slice hg.slice
  exact hk.swap

end Physical
end StableHeat
