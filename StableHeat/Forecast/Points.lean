import StableHeat.Forecast.Field

/-! Pointwise tracking of the approximating densities via the heat forecasts. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

namespace Run
variable (R : Run a μ d)
include R

open Clock
variable {x : ℝ} {j : ℕ}


def u (R : Run a μ d) := recover R.ha μ R.X

def observed (_R : Run a μ d) (t x : ℝ) :=
  0 < t ∧ ∀ n, DensityPoint (base a) (Cut.state a (d n) μ) (Cut.density a (d n) μ) t x

lemma ae_observed (ht : 0 < t) : ∀ᵐ x, R.observed t x :=
  (ae_all_iff.mpr fun n => Cut.density_point R.ha (R.hd n) μ ht).mono fun _ h => ⟨ht,h⟩

lemma pred_u : Predictable (stages a) R.u := recover_pred R.ha μ R.adapted

lemma u_nn (t w x) : 0 ≤ R.u t w x := le_max_right _ _

abbrev view (R : Run a μ d) (j) := forecast R.ha μ j R.X
abbrev approx (R : Run a μ d) (j n) := forecast R.ha μ j (Cut.state a (d n) μ)

lemma pred_view (j) : Predictable (stages a) (R.view j) := forecast_pred R.ha μ j R.adapted
lemma pred_approx (j n) : Predictable (flow a) (R.approx j n) :=
  forecast_pred R.ha μ j (fun _ _ => Cut.adapted _ _ _ _)

lemma view_tracks (j) (ht : 0 < t) (x) :
    Tracks (base a) (fun n ω => R.approx j n t ω x) (fun w => R.view j t w x) := by
  simp only [approx,view,forecast_eq R.ha μ j _ ht]
  exact (R.tracks _ (past_nn R.ha μ j t)).map (M_cont
    (sub_pos.mpr (scheduled R.ha μ j ht).1) x)

lemma viewUI (j) (ht : 0 < t) (x) :
    UI (base a) (fun n ω => R.approx j n t ω x) := by
  simp only [approx,forecast_eq R.ha μ j _ ht]
  exact R.evalUI (past_nn R.ha μ j t)
    (heatTest_data (sub_pos.mpr (scheduled R.ha μ j ht).1) x).toBB

lemma forecast_error (j n) (hx : R.observed t x) :
    Budget (base a) (fun ω => |Cut.density a (d n) μ t ω x - R.approx j n t ω x|) (rate j) := by
  simp only [approx,forecast_eq R.ha μ j _ hx.1]
  have hh := scheduled R.ha μ j hx.1
  exact (Cut.density_error R.ha (R.hd n) μ (past_nn R.ha μ j t) hh.1 (hx.2 n)
    (div_pos (rate_pos j) (by norm_num : (0:ℝ) < 8))).bigger hh.2.2

lemma densityUI (hx : R.observed t x) :
    UI (base a) (fun n ω => Cut.density a (d n) μ t ω x) := by
  refine UI.approx (fun n => (Cut.predictable _ _ _).sample _ _) fun ε he => ?_
  obtain ⟨j,hj⟩ := (rate_zero.eventually (ge_mem_nhds he)).exists
  exact ⟨_,R.viewUI j hx.1 x,fun n => (R.forecast_error j n hx).bigger hj⟩

lemma point (hx : R.observed t x) :
    Tracks (base a) (fun n ω => Cut.density a (d n) μ t ω x) (fun w => R.u t w x) := by
  let Z := fun n ω => Cut.density a (d n) μ t ω x
  have hu := R.densityUI hx
  have ht : Tracks (base a) Z (st Z) := hu.tracks
  have hm : Measurable (st Z) := mst hu.meas
  have hi : Integrable (st Z) (dist a) := hu.st_int ht hm
  have he (j) : dev (dist a) (st Z) (fun w => R.view j t w x) ≤ dime j := by
    have hb := (ht.sub (R.view_tracks j hx.1 x)).abs.fatou
      (mabs (hu.sub (R.viewUI j hx.1 x)).meas)
      (continuous_abs.measurable.comp (hm.sub ((R.pred_view j).sample _ _)))
      (Eventually.of_forall fun n => R.forecast_error j n hx)
    simpa only [dev,Real.eNorm_eq_ofReal_abs,rate_cap] using hb.cap
  have hh := (dev_series hm hi (fun j => (R.pred_view j).sample _ _) he).1
  filter_upwards [ht,hh,ht.nonneg (fun _ _ => Cut.density_nn _ _ _ _ _ _)] with w hw hh hn
  have he : R.u t w x = st Z w := by
    unfold u recover
    exact (congrArg (fun r => max r 0) hh.liminf_eq).trans (max_eq_left hn)
  rw [he]; exact hw

lemma budget_u (hx : R.observed t x) :
    Budget (dist a) (fun w => R.u t w x) (M t x μ) :=
  (R.point hx).fatou (R.densityUI hx).meas (R.pred_u.sample _ _)
    (Eventually.of_forall fun n => Cut.density_budget R.ha (R.hd n) μ hx.1 x)

lemma view_error (j) (hx : R.observed t x) :
    Budget (dist a) (fun w => |R.u t w x - R.view j t w x|) (rate j) :=
  ((R.point hx).sub (R.view_tracks j hx.1 x)).abs.fatou
    (mabs ((R.densityUI hx).sub (R.viewUI j hx.1 x)).meas)
    (continuous_abs.measurable.comp ((R.pred_u.sample _ _).sub ((R.pred_view j).sample _ _)))
    (Eventually.of_forall fun n => R.forecast_error j n hx)

end Run
end StableHeat.Joint
