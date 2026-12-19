import checks.CriticalLimit
import checks.Averaged
import checks.ComparisonScales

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
open Bands Jump.Tune

theorem exact_residual (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a)
    (T C : ℝ) (hL : 1 ≤ L) :
    ∃ R : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧ ∀ H ∈ Ioc (0:ℝ) 1,
      (∫ r in Ioc 0 H, (atH a hL H).residual C T a P τ u v r)/H =
        (unitCap T*C/drain a)*H^(Lambda a-1)*L^(1+Qr a-a) + R H := by
  refine ⟨fun H => unitCap T*512*tailAvg T P τ a hL u v H,?_,fun H hH => ?_⟩
  · have h : Tendsto (tailAvg T P τ a hL u v) (𝓝[>] 0) (𝓝 0) :=
      critical_limit spatialWeight T hx hy ha hτ hl hL
    simpa only [mul_zero] using h.const_mul (unitCap T*512)
  obtain ⟨B,_,hb⟩ := small_time_direct spatialWeight T hx hy ha hτ hl hL
  have hi := hb H hH 1 ⟨zero_lt_one,le_rfl⟩
  rw [one_mul] at hi
  have hj : IntegrableOn ((atH a hL H).mean P τ T a u v) (Ioc 0 H) := hi.int
  have hk := ((heatPow_int ha hH.1.le).const_mul C).mul_const ((atH a hL H).scale a)
  unfold Tune.residual
  rw [integral_const_mul,integral_add hk (hj.const_mul 512),integral_const_mul,
    integral_mul_const,integral_const_mul,heatPow_total ha hH.1.le,scale,
    atH_L,atH_δ _ _ hH.1,rpow_sub hH.1,rpow_one,← drain_scale ha hH.1]
  unfold tailAvg window Tune.mean tailExp
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.exact_residual
