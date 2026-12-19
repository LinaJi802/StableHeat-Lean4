import StableHeat.Physical.Flow

/-! Integrability of the domination used along a single characteristic. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (uncurried totals totals_int)
variable (q : Tune) {a h s t r : ℝ} {f g : ℝ → ℝ}

def chargeCap (a h U : ℝ) :=
  64 * Both.cap a * heatPow a h * (cutoffCost q a + (q.δ/2)^(1-a)*(Form.Z/√h*U))

lemma total_cap (hh : 0 < h) (hr : h ≤ r) (hf : Slice f) (hg : Slice g) (x) :
    A r x f g ≤ Form.Z/√h*(SPDE.total f+SPDE.total g) := by
  have hk := (heatTest_data (hh.trans_le hr) x).toBB
  rw [mul_add]
  exact add_le_add ((le_abs_self _).trans (hf.bound hk (heat_cap hh hr _)))
    ((le_abs_self _).trans (hg.bound hk (heat_cap hh hr _)))

lemma toll_cap (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hr : h ≤ r)
    (hf : Slice f) (hg : Slice g) (x) :
    Budget (Geometric.spatial a) (toll q a r x f g)
      (chargeCap q a h (SPDE.total f+SPDE.total g)) := by
  have hp := hh.trans_le hr
  have hn := A_nn hp hf.nn hg.nn x
  have hb := q.dp
  have ht := heatPow_pos a hh
  have hc := Both.cap_pos a
  refine (toll_budget q ha hp hf hg x).bigger (mul_le_mul
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hh hr
      (by linarith [ha.1] : (1-a)/2 ≤ 0)) (by positivity)) ?_
      (mul_nonneg (rpow_nonneg (q.σ_nn hn) _) hn) (by positivity))
  exact (width_linear q ha hn).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (total_cap hh hr hf hg x) (by positivity)))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

def fees (a t h x : ℝ) (u v : Density Ω) (p : Ito.Point Ω) :=
  toll q a (lag t h p.1.2) x (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2

lemma fees_int (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hh : 0 < h) (t x) :
    Integrable (fees q a t h x u v) (Ito.marks P a s t) := by
  have hm : Measurable (fees q a t h x u v) :=
    toll_meas q a x (by unfold lag; fun_prop : Measurable fun p : Ito.Point Ω => lag t h p.1.2)
      (mlift (uncurried hx.predictable)) (mlift (uncurried hy.predictable)) measurable_snd
  have hi : Integrable (fun w => chargeCap q a h (totals u v w)) (clock P s t) :=
    ((integrable_const (cutoffCost q a)).add (((totals_int hx hy hs t).const_mul (Form.Z/√h)).const_mul
      ((q.δ/2)^(1-a)))).const_mul _
  rw [Ito.marks,integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [hx.slices hs t,hy.slices hs t] with w hu hv
    exact (toll_cap q ha hh (lag_ge t h w.2) hu.slice hv.slice x).int
  · refine hi.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hx.slices hs t,hy.slices hs t] with w hu hv
    have hb := toll_cap q ha hh (lag_ge t h w.2) hu.slice hv.slice x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hb.le
    filter_upwards [hb.nn] with p hp
    exact Real.norm_of_nonneg hp

omit [IsProbabilityMeasure P] in
lemma no_jump (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : 0 < a) (hs : 0 ≤ s) (hh : 0 < h) (t x) :
    ∀ᵐ p ∂Ito.marks P a s t,
      total (Ito.observe (branch false t h x) (branch true t h x) u v p.1) = 0 →
      total (Ito.jump a (branch false t h x) (branch true t h x) u v p) = 0 := by
  have hf := (Ito.family (side_flow false hh x) t).base
  have hg := (Ito.family (side_flow true hh x) t).base
  have hm : Measurable (total ∘ Ito.observe (branch false t h x) (branch true t h x) u v) :=
    (by unfold total; fun_prop : Measurable total).comp
      (Ito.observe_meas hf hg hx.predictable hy.predictable)
  have hj : Measurable (total ∘ Ito.jump a (branch false t h x) (branch true t h x) u v) :=
    (by unfold total; fun_prop : Measurable total).comp
      (Ito.jump_meas _ hf hg hx.predictable hy.predictable)
  rw [Ito.marks,Measure.ae_prod_iff_ae_ae]
  · filter_upwards [hx.slices hs t,hy.slices hs t] with w hu hv
    simp only [obs_total,jump_total]
    exact no_impact ha (lag_pos hh t w.2) hu.slice hv.slice x
  · exact ((measurableSet_eq_fun (hm.comp measurable_fst) (measurable_const (a := (0:ℝ)))).compl.union
      (measurableSet_eq_fun hj (measurable_const (a := (0:ℝ))))).congr (by ext p; simp [imp_iff_not_or])

end StableHeat.Physical
