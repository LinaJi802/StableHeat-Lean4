import checks.StaticCoordinates

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open SPDE.Dynkin
variable {b d x : ℝ}
omit [IsProbabilityMeasure P] in
lemma fixed_no_jump (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : 0 < a) (hs : 0 ≤ s) (hh : 0 < h) (t x) :
    ∀ᵐ p ∂Ito.marks P a s t,
      total (Ito.observe (focus false (heatTest h x)) (focus true (heatTest h x)) u v p.1) = 0 →
      total (Ito.jump a (focus false (heatTest h x)) (focus true (heatTest h x)) u v p) = 0 := by
  have hf := (focus_family (Manuscript.Details.heat_smooth_test hh x) (fun y => (Jump.heat_pos hh x y).le) false).base
  have hg := (focus_family (Manuscript.Details.heat_smooth_test hh x) (fun y => (Jump.heat_pos hh x y).le) true).base
  have hm : Measurable (total ∘ Ito.observe (focus false (heatTest h x)) (focus true (heatTest h x)) u v) :=
    (by unfold total; fun_prop : Measurable total).comp
      (Ito.observe_meas hf hg hx.predictable hy.predictable)
  have hj : Measurable (total ∘ Ito.jump a (focus false (heatTest h x)) (focus true (heatTest h x)) u v) :=
    (by unfold total; fun_prop : Measurable total).comp
      (Ito.jump_meas _ hf hg hx.predictable hy.predictable)
  rw [Ito.marks,Measure.ae_prod_iff_ae_ae]
  · filter_upwards [hx.slices hs t,hy.slices hs t] with w hu hv
    simp only [fixed_obs_total,fixed_jump_total]
    exact no_impact ha hh hu.slice hv.slice x
  · exact ((measurableSet_eq_fun (hm.comp measurable_fst) (measurable_const (a := (0:ℝ)))).compl.union
      (measurableSet_eq_fun hj (measurable_const (a := (0:ℝ))))).congr (by ext p; simp [imp_iff_not_or])

end StableHeat.Physical

#print axioms StableHeat.Physical.fixed_no_jump

