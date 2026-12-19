import StableHeat.Joint.Run

/-! Backward heat martingales in the joint limit. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


lemma P_cont (hf : BB f) (hc : Continuous f) (t) : Continuous (P t f) := by
  obtain ⟨C,hC⟩ := hf.bound
  exact continuous_of_dominated (F := fun x y => f (x + √t*y)) (bound := fun _ => C)
    (fun x => (hf.integral t x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun _ => by rw [norm_eq_abs]; exact hC _)
    (integrable_const _) (ae_of_all _ fun _ => hc.comp (by fun_prop))

namespace Run
variable (R : Run a μ d)

lemma eval_int (ht : 0 ≤ t) (hf : BB f) (hc : Continuous f) :
    Integrable (fun w => eval (R.X t w) f) (dist a) :=
  (R.evalUI ht hf).st_int (R.read ht hf hc) ((eval_meas hf).comp (R.meas ht))

lemma mean (ht : 0 ≤ t) (hf : BB f) (hc : Continuous f) :
    (∫ w, eval (R.X t w) f ∂dist a) = eval μ (P t f) := by
  have hh := (R.evalUI ht hf).expect (R.read ht hf hc) ((eval_meas hf).comp (R.meas ht))
  exact tendsto_nhds_unique_of_eventuallyEq hh tendsto_const_nhds
    (Eventually.of_forall fun n => Cut.heat_mean R.ha (R.hd n) μ ht hf)

lemma mass_mean (ht : 0 ≤ t) : (∫ w, mass (R.X t w) ∂dist a) = mass μ := by
  have hu := R.mean ht (BB.const 1) continuous_const
  rw [show P t (fun _ => 1) = fun _ => 1 from funext (P_const 1 t)] at hu
  simpa using hu

lemma mass_budget (ht : 0 ≤ t) : Budget (dist a) (fun w => mass (R.X t w)) (mass μ) :=
  ⟨ae_of_all _ fun _ => mass_nn _,by simpa using R.eval_int ht (BB.const 1) continuous_const,
    (R.mass_mean ht).le⟩

lemma heat_set (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) (hc : Continuous f)
    {A : Set Space} (hA : MeasurableSet[stages a s] A) :
    (∫ w in A, eval (R.X t w) f ∂dist a) = ∫ w in A, eval (R.X s w) (P (t-s) f) ∂dist a :=
  set_transfer ((flow a).le s) (R.evalUI (hs.trans hst) hf) (R.evalUI hs (hf.propagate _))
    (R.read (hs.trans hst) hf hc) (R.read hs (hf.propagate _) (P_cont hf hc _))
    ((eval_meas hf).comp (R.meas (hs.trans hst)))
    ((eval_meas (hf.propagate _)).comp (R.meas hs))
    (fun n _ hA => Cut.heat_set R.ha (R.hd n) μ hs hst hf hA) A hA

lemma backward (hs : 0 ≤ s) (hst : s ≤ t) (htr : t ≤ r) (hf : BB f) (hc : Continuous f)
    {A : Set Space} (hA : MeasurableSet[stages a s] A) :
    (∫ w in A, eval (R.X t w) (P (r-t) f) ∂dist a) =
      ∫ w in A, eval (R.X s w) (P (r-s) f) ∂dist a := by
  rw [R.heat_set hs hst (hf.propagate _) (P_cont hf hc _) hA]
  have he : P (t-s) (P (r-t) f) = P (r-s) f := by
    ext y
    rw [semigroup hf (sub_nonneg.mpr hst) (sub_nonneg.mpr htr),show t-s+(r-t) = r-s by ring]
  rw [he]

lemma mass_set (hs : 0 ≤ s) (hst : s ≤ t)
    {A : Set Space} (hA : MeasurableSet[stages a s] A) :
    (∫ w in A, mass (R.X t w) ∂dist a) = ∫ w in A, mass (R.X s w) ∂dist a := by
  have hh := R.heat_set hs hst (BB.const 1) continuous_const hA
  rw [show P (t-s) (fun _ => 1) = fun _ => 1 from funext (P_const 1 _)] at hh
  simpa using hh

end Run
end StableHeat.Joint
