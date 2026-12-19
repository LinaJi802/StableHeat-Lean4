import StableHeat.Stop.Clock
import StableHeat.Stop.Convergence

/-! Every joint limit is a solution of Definition 1.1 driven by the same Poisson measure. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}


namespace Run
variable (R : Run a μ d)


lemma equation {σ : Room a → ℝ} (hσ : IsStoppingTime (F a) (fun w => ((σ : Room a → ℝ) w : WithTop ℝ)))
    (hf : Test f) (hs : 0 ≤ s) (hst : s ≤ t) :
    IsIntegral (rain a) (∀ x, 0 ≤ f x) s t (integrand a R.field f σ s t)
      (innovation R.state f σ s t) := by
  have hν := (completion_preserves (dist a)).prod (MeasurePreserving.id (intensity a))
  have hi := R.input_int hs t hf.smooth.bb
  have hm := (R.input_known s t hf.meas).meas
  exact stopped R.pathwise hf hσ (fun _ hs _ hst => R.weak hs hst hf.smooth) hs hst
    (hm.comp hν.measurable) ((hν.integrable_comp hi.1).mpr hi)

theorem solution : Solution (rain a) μ R.state R.field := by
  obtain ⟨τ,hτ⟩ := localize (Q a) (X := R.state) (fun _ => R.state_adapted) R.pathwise
  exact ⟨fun _ => R.state_adapted,ae_of_all _ R.pathwise,R.state_initial,R.field_nn,R.field_pred,
    R.rep,τ,hτ,fun n _ hf _ hs _ hst => R.equation (hτ.stopping n) hf hs hst⟩

end Run

def canonicalRun (ha : a ∈ Ioo (1:ℝ) 2) (μ) := Run.build ha μ rate_pos rate_zero

theorem weak_existence (ha : a ∈ Ioo (1:ℝ) 2) (μ) :
    ∃ X u, Solution (rain a) μ X u :=
  ⟨_,_,(canonicalRun ha μ).solution⟩

end StableHeat.Joint

