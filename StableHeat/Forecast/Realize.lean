import StableHeat.Forecast.Right

/-! Adapted càdlàg versions in the completed common noise space. -/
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


open scoped Classical

def state (R : Run a μ d) : Path (Room a) := fun t w =>
  if Skeleton (fun r => R.X r (back a w)) then R.path (max t 0) (back a w) else μ

def field (R : Run a μ d) : Density (Room a) := fun t w => R.u t (back a w)

lemma version (ht : 0 ≤ t) :
    R.state t =ᵐ[Q a] R.X t ∘ back a := by
  have h := (completion_preserves (dist a)).quasiMeasurePreserving
  filter_upwards [h.ae R.skeleton,h.ae (R.modification ht)] with w hw he
  simp only [state,back,ite_eq_left hw,max_eq_left ht,Function.comp_apply]
  exact he

lemma state_adapted (ht : 0 ≤ t) : Measurable[F a t] (R.state t) := by
  intro A hA
  have hm := (R.adapted t ht).comp (Joint.adapted a t)
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := Q a) (hm hA) ?_
  filter_upwards [R.version ht] with w hw
  simp only [mem_preimage,hw]

lemma pathwise (w) : IsCadlag (fun t => R.state (max t 0) w) := by
  by_cases h : Skeleton (fun r => R.X r (back a w))
  · simpa only [state,ite_eq_left h,max_eq_left (le_max_right _ _)] using!
      (show IsCadlag (fun t => R.path (max t 0) (back a w)) from h.cadlag)
  · simpa only [state,ite_eq_right h] using (IsCadlag.const (X := ℝ) (c := μ))

lemma state_joint : Measurable (fun z : Room a × ℝ => R.state z.2 z.1) := by
  have he (s) : R.state (max s 0) = R.state s := by
    ext w : 1
    simp [state]
  refine joint_right (X := R.state) (fun t => ?_) (fun w => ?_)
  · rw [← he t]; exact (R.state_adapted (le_max_right _ _)).mono ((F a).le _) le_rfl
  simpa only [he] using (R.pathwise w).isRightContinuous

lemma state_initial : ∀ᵐ w ∂Q a, R.state 0 w = μ := by
  filter_upwards [R.version le_rfl,
    (completion_preserves (dist a)).quasiMeasurePreserving.ae R.initial] with w hw he
  exact hw.trans he

lemma field_nn (t w x) : 0 ≤ R.field t w x := R.u_nn _ _ _

lemma field_pred : Predictable (F a) R.field := by
  have hx : ∀ t ≥ 0, Measurable[F a t] (R.X t ∘ back a) :=
    fun t ht => (R.adapted t ht).comp (Joint.adapted a t)
  exact recover_pred R.ha μ hx

lemma state_rep (ht : 0 < t) :
    ∀ᵐ w ∂Q a, Represents (R.state t w) (R.field t w) := by
  filter_upwards [R.version ht.le,
    (completion_preserves (dist a)).quasiMeasurePreserving.ae (R.represents_at ht)] with w hw he
  rw [hw]; exact he

end Run
end StableHeat.Joint
