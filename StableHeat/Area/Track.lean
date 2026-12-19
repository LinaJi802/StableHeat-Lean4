import StableHeat.Area.Process

/-! On the coupling, the integrated masses converge along both cutoff sequences, by the strong space-time L¹ bound. -/
noncomputable section
namespace StableHeat.Area
open Set Real MeasureTheory Filter Topology Function SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a b s t r c d e ξ ε : ℝ} {μ : State} {A : Set Ω} {f : Ω → ℝ} {Z W : ℝ → Ω → ℝ}

open Joint Cloud Loeb Poisson
variable {X : Path Ω} {u : Density Ω}

def window (z : ℝ × ℝ) := if z.1 ∈ band then (1:ℝ) else 0
lemma mwindow : Measurable window :=
  Measurable.ite (measurable_fst measurableSet_Ioc) measurable_const measurable_const
lemma window_le (z) : |window z| ≤ 1 := by unfold window; split <;> simp

def readArea (u : Density Ω) (w : Ω) := ∫ z, panel u w z * window z ∂strip 3

lemma area_field (hp : Predictable ℱ u) (hn : ∀ t w x, 0 ≤ u t w x)
    (hr : Distribution P X u) (hi : ∀ᵐ w ∂P, Integrable (panel u w) (strip 3)) :
    readArea u =ᵐ[P] area X := by
  filter_upwards [observed_slices hp hn hr 3,hi] with w hw he
  rw [area_eq,readArea,integral_prod _ (test_int he mwindow window_le)]
  unfold total time band
  rw [← Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left zero_le_one :
    Ioc (1:ℝ) 3 ⊆ Ioc 0 3),← integral_indicator (s := Ioc (1:ℝ) 3) measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [hw] with r hh
  by_cases hy : r ∈ Ioc 1 3
  · rw [indicator_of_mem hy]
    simpa only [panel,window,band,ite_eq_left hy,mul_one] using! hh.total
  simp [window,band,hy]

def cutoff (a : ℝ) (μ : State) (d : ℝ) := area (Cut.state a d μ)

lemma mcutoff (a μ d) : Measurable (cutoff a μ d) :=
  area_meas (Cut.mstate _ _ _ measurable_snd measurable_fst)

variable {D E : ℕ → ℝ}

lemma track (R : Run a μ D) :
    ∀ᵐ w ∂Q a, Tendsto (fun n => cutoff a μ (D n) ((back a w).get n)) Loeb.L
      (𝓝 (area R.state w)) := by
  have hh := strong_test (R.strong 3) mwindow window_le
  have he n := area_field (Cut.predictable _ _ _) (Cut.density_nn _ _ _)
    (X := Cut.state a (D n) μ) (Cut.represents R.ha (R.hd n) μ) ((R.strong 3).int n)
  have h := (completion_preserves (dist a)).quasiMeasurePreserving
  have hv := area_field R.field_pred R.field_nn (X := R.state) R.rep (R.field_int 3)
  filter_upwards [h.ae hh,h.ae (Loeb.points he),hv] with w hw hy hx
  rw [← hx]
  exact hw.congr' hy

end StableHeat.Area

