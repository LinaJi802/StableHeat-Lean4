import checks.LayerBound
import checks.UniformShortTime
import checks.ComparisonScales
import checks.FluxByCalculus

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

lemma layer_debit (T) (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.δ →
    Budget (zone spatialWeight P τ T) (q.debit a h u v)
      (C*heatPow a h*q.scale a+512*q.mean P τ T a u v h) := by
  obtain ⟨B,hB,hb⟩ := source_layer_budget spatialWeight T hx hy ha hτ
  obtain ⟨D,hD,hd⟩ := bias_budget_direct spatialWeight T hx hy ha hτ
  obtain ⟨E,hE,he⟩ := R_budget_direct spatialWeight T hx hy ha hτ
  have hp := price_pos a
  refine ⟨price a*B+5*D,by positivity,fun t r hr ht => ?_⟩
  have hi := he t r hr (ht.trans t.dB)
  have hj : Budget (zone spatialWeight P τ T) (t.Rₛ a r u v) (t.mean P τ T a u v r) :=
    ⟨hi.nn,hi.int,le_rfl⟩
  rw [← t.cost_eq]
  exact (((hb t r hr ht).scale (t.k_pos _ hr).le).add
    ((hd t r hr (ht.trans t.dB)).scale (by norm_num : (0:ℝ) ≤ 5))).add (hj.scale (by norm_num))

theorem layer_absorption (T) (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h ∈ Ioc (0:ℝ) 1, h^γ a ≤ q.δ →
    Physical.flux q τ T P a u v h ≤ q.k a h * Physical.deficit q τ T P X Y u v h +
      q.residual C T a P τ u v h := by
  obtain ⟨C,hC,hc⟩ := layer_debit T hx hy ha hτ
  refine ⟨C,hC,fun t r hr ht => ?_⟩
  have hi := hc t r hr.1 ht
  have hg := (spaceGap_int t hx hy hτ.le hr T).const_mul (t.k a r)
  have hd := hi.int.const_mul (unitCap T)
  rw [t.flux_integral_calculus hx hy ha hτ.le hr T,deficit_jensen t hx hy hτ.le hr T]
  refine (integral_mono_ae (t.weightedJ_int_calculus hx hy ha hτ.le hr T) (hg.add hd)
    (t.weighted_bound_calculus hx hy ha hτ.le hr T)).trans ?_
  rw [integral_add' hg hd,integral_const_mul,integral_const_mul,Tune.residual]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi.le (unitCap_pos T).le)

end Details

end Manuscript

#print axioms Manuscript.Details.layer_debit
#print axioms Manuscript.Details.layer_absorption

