import checks.ZoomIntegral
import checks.MovingProfile

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)
open Growth Sampling
variable {f g : ℝ → ℝ}

def weight := D.h^(-p a)
def densityFactor := D.h^(-γ a)

lemma weight_pos : 0 < D.weight := rpow_pos_of_pos D.hh _
lemma density_pos : 0 < D.densityFactor := rpow_pos_of_pos D.hh _

lemma weight_eq : D.weight = 1 / D.h^(p a) := by
  rw [weight,rpow_neg D.hh.le,one_div]

lemma density_eq : D.densityFactor = D.weight * √D.h := by
  rw [densityFactor,weight,sqrt_eq_rpow,← rpow_add D.hh]
  congr 1
  unfold γ
  ring

def state (μ : State) : State := D.weight.toNNReal • μ.map D.offset

lemma state_raw (μ) : (D.state μ : Measure ℝ) =
    ENNReal.ofReal D.weight • (μ : Measure ℝ).map D.offset := by
  rw [state,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_map]
  rfl

lemma state_cont : Continuous D.state :=
  (continuous_const (y := D.weight.toNNReal)).smul (FiniteMeasure.continuous_map D.coffset)

lemma state_meas : Measurable D.state := D.state_cont.measurable

lemma state_order (h : (η : Measure ℝ) ≤ μ) :
    (D.state η : Measure ℝ) ≤ D.state μ := by
  rw [D.state_raw,D.state_raw]
  intro B
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.map_mono h D.coffset.measurable B) _

lemma eval_state (μ) (hf : Measurable f) :
    eval (D.state μ) f = D.weight * eval μ (f ∘ D.offset) := by
  rw [SPDE.eval,D.state_raw,integral_smul_measure,ENNReal.toReal_ofReal D.weight_pos.le,smul_eq_mul,
    integral_map D.coffset.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

lemma eval_zoom (μ) (hf : Measurable f) :
    eval (D.state μ) f = eval μ (zoom a D.h D.ξ f) := by
  rw [D.eval_state μ hf,SPDE.eval,← integral_const_mul]
  rfl

lemma state_mass (μ) : mass (D.state μ) = D.weight * mass μ := by
  have he := D.eval_state μ (measurable_const (a := (1:ℝ)))
  simpa only [comp_def,eval_one] using he

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.density_eq
#print axioms StableHeat.Restart.Zoom.state_cont
#print axioms StableHeat.Restart.Zoom.state_order
#print axioms StableHeat.Restart.Zoom.eval_zoom
#print axioms StableHeat.Restart.Zoom.state_mass

