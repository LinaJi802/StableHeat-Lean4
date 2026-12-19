import StableHeat.Growth
import StableHeat.Screen

/-! The prescribed predictable version at each point is a measurable decoder of the path. Its joint law with the state is independent of the cutoff sequence. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


open Clock
variable {x : ℝ} {e : ℕ → ℝ}

def reading (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (t x : ℝ) (v : SPDE.Sample) :=
  (coordinatePath t v,recover ha μ coordinatePath t v x)

lemma reading_meas (ha : a ∈ Ioo (1:ℝ) 2) (μ t x) : Measurable (reading ha μ t x) := by
  let m := (inferInstance : MeasurableSpace SPDE.Sample)
  let ℱ : Filtration ℝ m := Filtration.const ℝ m le_rfl
  have hm (t) (_ : 0 ≤ t) : Measurable[ℱ t] (coordinatePath t) := measurable_pi_apply _
  exact (measurable_pi_apply _).prodMk ((recover_pred ha μ hm).sample _ _)

namespace Run
variable (R : Run a μ d)

def observe (R : Run a μ d) (t x : ℝ) (w : Space) := (R.X t w,R.u t w x)

lemma observe_meas (ht : 0 ≤ t) (x) : Measurable (R.observe t x) :=
  (R.meas ht).prodMk (R.pred_u.sample _ _)

lemma observation (ht : 0 ≤ t) (x) :
    (dist a).map (R.observe t x) = ((Q a).map (samples R.state)).map (reading R.ha μ t x) := by
  have hh : MeasurePreserving (back a) (Q a) (dist a) := completion_preserves _
  refine (congrArg (Measure.map (R.observe t x)) hh.map_eq.symm).trans ?_
  rw [Measure.map_map (R.observe_meas ht _) hh.measurable,
    Measure.map_map (reading_meas _ _ _ _) R.solution.sample_meas]
  apply Measure.map_congr
  filter_upwards [R.version ht,ae_all_iff.mpr (fun i => R.version (moment_nn i))] with w hv hw
  have he (j t) : R.state (Clock.past R.ha μ j t) w =
      R.X (Clock.past R.ha μ j t) (back a w) := hw (index R.ha μ j t)
  change R.state t w = R.X t (back a w) at hv
  simp only [Function.comp_apply,observe,reading,Run.u,recover,forecast,sample,coordinatePath,samples,
      max_eq_left (past_nn _ _ _ _),max_eq_left ht,← he,← hv]
  rfl

lemma same_observation (S : Run a μ e) (ht : 0 ≤ t) (x) :
    (dist a).map (R.observe t x) = (dist a).map (S.observe t x) := by
  rw [R.observation ht,S.observation ht,R.solution.same_law S.solution R.ha]

lemma room_observation (ht : 0 ≤ t) (x) :
    (Q a).map (fun w => (R.state t w,R.field t w x)) = (dist a).map (R.observe t x) := by
  have hh : MeasurePreserving (back a) (Q a) (dist a) := completion_preserves _
  refine Eq.trans ?_ (congrArg (Measure.map (R.observe t x)) hh.map_eq)
  rw [Measure.map_map (R.observe_meas ht _) hh.measurable]
  exact Measure.map_congr ((R.version ht).mono fun _ hw => Prod.ext hw rfl)

lemma observe_cut (hx : R.observed t x) :
    Tracks (base a) (fun n ω => (Cut.state a (d n) μ t ω,Cut.density a (d n) μ t ω x))
      (R.observe t x) :=
  (R.tracks t hx.1.le).pair (R.point hx)

end Run
end StableHeat.Joint
