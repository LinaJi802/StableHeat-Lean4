import checks.KernelTimeDerivative

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)

def speed (h : ℝ) := Form.Z/√h/h
lemma speed_pos (hh : 0 < h) : 0 < speed h :=
  div_pos (div_pos Form.Z_pos (sqrt_pos.mpr hh)) hh
lemma speed_order (hh : 0 < h) (ht : h ≤ t) : speed t ≤ speed h := by
  unfold speed
  exact (div_le_div_of_nonneg_left
    (div_nonneg Form.Z_pos.le (sqrt_nonneg _)) hh ht).trans
      (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left Form.Z_pos.le (sqrt_pos.mpr hh) (sqrt_le_sqrt ht)) hh.le)

lemma smoothed_state (hh : 0 < h) (ht : h < t) (x) (μ : State) :
    DCap (fun r => M r x μ) t (speed h * mass μ) := by
  let F := fun (r y : ℝ) => heatTest r x y
  have hm (r) (hr : r ∈ Ioi h) : AEStronglyMeasurable (F r) (μ : Measure ℝ) :=
    (heatTest_data (hh.trans hr) x).meas.aestronglyMeasurable
  have hi : Integrable (F t) (μ : Measure ℝ) := (heatTest_data (hh.trans ht) x).integrable
  have hc : (∫ _y, speed h ∂(μ : Measure ℝ)) = speed h * mass μ := by
    rw [integral_const,smul_eq_mul,measureReal_def,← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal,mass,mul_comm]
  rw [← hc]
  refine (integrate_derivative (Ioi_mem_nhds ht) hm hi (integrable_const _) ?_).2.2
  exact ae_of_all _ fun y r hr => DCap.of_deriv (kernel_slope (hh.trans hr) (y-x))
    ((kernel_derivative_bound (hh.trans hr) _).trans (speed_order hh (le_of_lt hr)))

end Details

end Manuscript

#print axioms Manuscript.Details.speed_pos
#print axioms Manuscript.Details.speed_order
#print axioms Manuscript.Details.smoothed_state

