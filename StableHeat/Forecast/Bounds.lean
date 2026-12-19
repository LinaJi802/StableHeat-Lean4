import StableHeat.Forecast.Points

/-! Integrated prediction costs on space and on finite space-time strips. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


open Clock
def cost (μ : State) (j : ℕ) (t x : ℝ) := min (rate j) (2*M t x μ)
def meter (μ : State) (j : ℕ) (t : ℝ) := ∫ x, cost μ j t x

lemma cost_nn (μ j) (ht : 0 < t) (x) : 0 ≤ cost μ j t x :=
  le_min (rate_pos j).le (mul_nonneg (by norm_num) (M_nn ht _ _))

lemma cost_meas (μ j) : Measurable (Function.uncurry (cost μ j)) :=
  measurable_const.min (measurable_const.mul
    (Physical.mM measurable_const measurable_fst measurable_snd))

lemma meter_meas (μ j) : Measurable (meter μ j) := param_integral (cost_meas μ j)

lemma M_budget (μ) (ht : 0 < t) :
    Budget volume (fun x => M t x μ) (mass μ) :=
  ⟨ae_of_all _ fun _ => M_nn ht _ _,(Physical.state_slice ht μ).1.int,(Physical.state_slice ht μ).2.le⟩

lemma cost_budget (μ j) (ht : 0 < t) : Budget volume (cost μ j t) (2*mass μ) := by
  have hm : Measurable (cost μ j t) := measurable_const.min
    (measurable_const.mul (M_space ht μ).measurable)
  have hh := (M_budget μ ht).scale (show (0:ℝ) ≤ 2 by norm_num)
  exact hh.mono hm (ae_of_all _ (cost_nn μ j ht))
    (ae_of_all _ fun x => min_le_right (rate j) (2 * M t x μ))

lemma meter_nn (μ j) (ht : 0 < t) : 0 ≤ meter μ j t := integral_nonneg (cost_nn μ j ht)

lemma meter_zero (μ) (ht : 0 < t) : Tendsto (fun j => meter μ j t) atTop (𝓝 0) := by
  have hz : (∫ _ : ℝ, (0:ℝ)) = 0 := integral_zero _ _
  rw [← hz]
  refine tendsto_integral_of_dominated_convergence (fun x => 2*M t x μ)
    (fun j => (cost_budget μ j ht).int.1) ((M_budget μ ht).int.const_mul _)
    (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (cost_nn _ _ ht _)]
    exact min_le_right _ _
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rate_zero
      (fun _ => cost_nn _ _ ht _) (fun _ => min_le_left _ _)

lemma two_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ} {A B}
    (h : Budget P f A) (k : Budget P g A) (hh : Budget P (fun w => |f w-g w|) B) :
    Budget P (fun w => |f w-g w|) (min B (2*A)) := by
  have hu := h.add k
  refine ⟨hh.nn,hh.int,le_min hh.le ?_⟩
  rw [two_mul]
  refine (integral_mono_ae hh.int hu.int ?_).trans hu.le
  filter_upwards [h.nn,k.nn] with w hf hg
  simpa only [abs_of_nonneg (show 0 ≤ f w from hf),abs_of_nonneg (show 0 ≤ g w from hg)]
    using abs_sub (f w) (g w)

namespace Run
variable (R : Run a μ d)
include R

lemma approx_budget (j n) (ht : 0 < t) (x) :
    Budget (base a) (fun ω => R.approx j n t ω x) (M t x μ) := by
  refine ⟨ae_of_all _ fun _ => forecast_nn _ _ _ _ _ _ _,(R.viewUI j ht x).int n,?_⟩
  let s := Clock.past R.ha μ j t
  have hs : 0 ≤ s := past_nn _ _ _ _
  have hh : 0 < t-s := sub_pos.mpr (scheduled R.ha μ j ht).1
  simp only [approx,forecast_eq R.ha μ j _ ht]
  change (∫ ω, eval (Cut.state a (d n) μ s ω) (heatTest (t-s) x) ∂base a) ≤ _
  rw [Cut.heat_mean R.ha (R.hd n) μ hs (heatTest_data hh x).toBB,
    Cut.heat_chain μ hs hh,add_sub_cancel]

lemma view_budget (j) (ht : 0 < t) (x) :
    Budget (dist a) (fun w => R.view j t w x) (M t x μ) :=
  (R.view_tracks j ht x).fatou (R.viewUI j ht x).meas ((R.pred_view j).sample _ _)
    (Eventually.of_forall fun n => R.approx_budget j n ht x)

lemma cost_view (j) {x} (hx : R.observed t x) :
    Budget (dist a) (fun w => |R.u t w x - R.view j t w x|) (cost μ j t x) :=
  two_cost (R.budget_u hx) (R.view_budget j hx.1 x) (R.view_error j hx)

lemma cost_approx (j n) {x} (hx : R.observed t x) :
    Budget (base a) (fun ω => |Cut.density a (d n) μ t ω x - R.approx j n t ω x|)
      (cost μ j t x) :=
  two_cost (Cut.density_budget R.ha (R.hd n) μ hx.1 x)
    (R.approx_budget j n hx.1 x) (R.forecast_error j n hx)

end Run
end StableHeat.Joint
