import checks.CompactHeatSlope
import StableHeat.Weight.Duality

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

lemma M_slope (ht : 0 < t) (x : ℝ) (μ : State) :
    Integrable (fun y => kernelSlope t (y-x)) (μ : Measure ℝ) ∧
    HasDerivAt (fun h => M h x μ) (∫ y, kernelSlope t (y-x) ∂(μ : Measure ℝ)) t := by
  let F (r y : ℝ) := heatTest r x y
  have hh := half_pos ht
  have hm (r) (hr : r ∈ Ioi (t/2)) : AEStronglyMeasurable (F r) (μ : Measure ℝ) :=
    (heatTest_data (hh.trans hr) x).meas.aestronglyMeasurable
  have hi : Integrable (F t) (μ : Measure ℝ) := (heatTest_data ht x).integrable
  have hd := integrate_derivative (Ioi_mem_nhds (half_lt_self ht)) hm hi
    (integrable_const (speed (t/2))) (ae_of_all _ fun y r hr =>
      DCap.of_deriv (kernel_slope (hh.trans hr) (y-x))
        ((kernel_derivative_bound (hh.trans hr) _).trans (speed_order hh (le_of_lt hr))))
  have he : (fun y => deriv (fun r => F r y) t) = fun y => kernelSlope t (y-x) :=
    funext fun y => (kernel_slope ht (y-x)).deriv
  rw [he] at hd
  exact ⟨hd.1,hd.2.1⟩

theorem M_slope_le (ht : 0 < t) (x : ℝ) (μ : State) :
    ‖deriv (fun h => M h x μ) t‖ ≤ 4/t * M (2*t) x μ := by
  rw [(M_slope ht x μ).2.deriv,M,SPDE.eval,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((heatTest_data (by positivity : 0 < 2*t) x).integrable.const_mul _)
    (ae_of_all _ fun y => slope_gaussian ht _)

end Details

end Manuscript

#print axioms Manuscript.Details.M_slope
#print axioms Manuscript.Details.M_slope_le

