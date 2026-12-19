import checks.LayerAbsorption
import checks.AsymptoticByJumps
import checks.DampingMass
import checks.ComparisonScales
import checks.HeatByIntegration
import checks.LowerEndpointLimit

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

/-- The sole analytic input for the weighted-layer step. This can be
obtained either by moving along a heat characteristic or with fixed tests. -/
def HasIncrements (P : Measure Ω) (a : ℝ) (X Y : SPDE.Path Ω)
    (u v : SPDE.Density Ω) : Prop :=
  ∀ (q : Jump.Tune) {τ T : ℝ}, 0 ≤ τ → τ ≤ T →
    Balance.Increment (Physical.deficit q τ T P X Y u v) (Physical.deltaF q τ T P X Y) (Physical.flux q τ T P a u v)

theorem layer_average (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hinc : HasIncrements P a X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (ht : τ ≤ T) (hl : 1 ≤ Lambda a) :
    ∃ C > 0, ∀ {L : ℝ} (hL : 1 ≤ L), ∀ H ∈ Ioc (0:ℝ) 1,
      let q := atH a hL H
      let w := Balance.factor (q.k a)
      (∫ h in Ioc 0 H, w h * (score q T P X Y T h - score q T P X Y τ h)) ≤
        -w H * Physical.deficit q τ T P X Y u v H +
          ∫ h in Ioc 0 H, w h * q.residual C T a P τ u v h := by
  obtain ⟨C,hC,hc⟩ := layer_absorption T hx hy ha hτ
  refine ⟨C,hC,fun {L} hL H hH => ?_⟩
  let q := atH a hL H
  have hi : IntegrableOn (q.k a) (Ioc 0 H) := (heatPow_int ha hH.1.le).const_mul _
  exact (hinc q hτ.le ht).weighted_by_limit hH (fun _ hr => (q.k_pos _ hr).le)
    hi (residual_budget_direct T hx hy ha hτ hl hL hH hC.le).int
    (fun _ hh => hc q _ ⟨hh.1,hh.2.trans hH.2⟩ (atH_unit ha hL hh))

end Details

end Manuscript

#print axioms Manuscript.Details.layer_average

