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
def fixedFees (a h x : ℝ) (u v : Density Ω) (p : Ito.Point Ω) :=
  toll q a h x (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2

lemma fixedFees_int (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hh : 0 < h) (t x) :
    Integrable (fixedFees q a h x u v) (Ito.marks P a s t) := by
  have hm : Measurable (fixedFees q a h x u v) :=
    toll_meas q a x (measurable_const (a := h))
      (mlift (uncurried hx.predictable)) (mlift (uncurried hy.predictable)) measurable_snd
  have hi : Integrable (fun w => chargeCap q a h (Dynkin.totals u v w)) (clock P s t) :=
    ((integrable_const (cutoffCost q a)).add (((Dynkin.totals_int hx hy hs t).const_mul (Form.Z/√h)).const_mul
      ((q.δ/2)^(1-a)))).const_mul _
  rw [Ito.marks,integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [hx.slices hs t,hy.slices hs t] with w hu hv
    exact (toll_cap q ha hh (le_refl h) hu.slice hv.slice x).int
  · refine hi.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hx.slices hs t,hy.slices hs t] with w hu hv
    have hb := toll_cap q ha hh (le_refl h) hu.slice hv.slice x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hb.le
    filter_upwards [hb.nn] with p hp
    exact Real.norm_of_nonneg hp

end StableHeat.Physical

#print axioms StableHeat.Physical.fixedFees_int

