import StableHeat.Strong.Drift

/-! Tracking the tested innovations on the common probability space. -/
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


def rawOutput (R : Run a μ d) (s t) (f : ℝ → ℝ) (w : Space) :=
  eval (R.X t w) f - eval (R.X s w) f - smoothDrift s t f R.u w

lemma output_meas (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f) :
    Measurable (R.rawOutput s t f) :=
  (((eval_meas hf.bb).comp (R.meas (hs.trans hst))).sub
    ((eval_meas hf.bb).comp (R.meas hs))).sub (smooth_meas s t hf R.pred_u)

lemma output_eq (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f) :
    output R.state f s t =ᵐ[Q a] R.rawOutput s t f ∘ back a := by
  have hi := (completion_preserves (dist a)).quasiMeasurePreserving.ae (R.strong t).limit_int
  have he := drift_eq R.field_pred R.field_nn (X := R.state) R.rep hi hf hs
  filter_upwards [R.version hs,R.version (hs.trans hst),he] with w hw hj hk
  rw [output,hw,hj,hk]
  rfl

lemma tracks_single (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f) :
    Tracks (base a) (fun n => centered a (single a (d n) μ s t f)) (R.rawOutput s t f) := by
  obtain ⟨C,hC⟩ := probe_bnd s t hf
  have hh := ((R.read (hs.trans hst) hf.bb hf.smooth.continuous).sub
    (R.read hs hf.bb hf.smooth.continuous)).sub
    ((Tracks.const (base a) (1/2:ℝ)).mul (strong_test (R.strong t) (probe_meas s t hf) hC))
  have hd (n) := drift_eq (Cut.predictable _ _ _) (Cut.density_nn _ _ _)
    (X := Cut.state a (d n) μ) (Cut.represents R.ha (R.hd n) μ) ((R.strong t).int n) hf hs
  have he (n) := Cut.weak R.ha (R.hd n) μ hs hst hf
  filter_upwards [hh,Loeb.points hd,Loeb.points he] with w hw he hj
  refine hw.congr' ?_
  filter_upwards [he,hj] with n hn hk
  rw [hn] at hk
  exact hk

end Run
end StableHeat.Joint

