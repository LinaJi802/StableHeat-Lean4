import checks.HeatSmoothTest
import checks.SmoothTests

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}

lemma heat_test_drift (hh : 0 < h) (x : ℝ) (ν : State) :
    (1/2:ℝ) * SPDE.eval ν (SPDE.lap (heatTest h x)) = deriv (fun r => M r x ν) h := by
  rw [(M_slope hh x ν).2.deriv,SPDE.eval,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => heat_laplacian hh x y)

omit m in
lemma drift_eq_partial (X : SPDE.Path Ω) (hh : 0 < h) (x s t : ℝ) (ω : Ω) :
    drift X (heatTest h x) ω s t =
      ∫ z in Ioc s t, deriv (fun r => M r x (X z ω)) h := by
  rw [drift,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => heat_test_drift hh x _)

/-- Physical-time dynamics at fixed mollification, with the ordinary drift
written as differentiation in heat time. -/
theorem fixed_heat_equation (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) (x) :
    LocalIntegral N s t (Joint.source a u (heatTest h x) s t)
      (fun ω => M h x (X t ω) - M h x (X s ω) -
        ∫ z in Ioc s t, deriv (fun r => M r x (X z ω)) h) := by
  refine (smooth_test hx ha hs ht (heat_smooth_test hh x)).congr (ae_of_all _ fun w => ?_)
  rw [Joint.output,drift_eq_partial X hh]
  rfl

end Details

end Manuscript

#print axioms Manuscript.Details.heat_test_drift
#print axioms Manuscript.Details.drift_eq_partial
#print axioms Manuscript.Details.fixed_heat_equation

