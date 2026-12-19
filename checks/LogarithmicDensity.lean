import checks.ComparableRate
import checks.ComparisonLoss

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C H L b k ε : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
open Geometric Jump.Tune
variable {d : ℝ → ℝ}

theorem log_integral_finite (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hτ : 0 < τ) (T : ℝ) :
    (∫⁻ h in Ioc (0:ℝ) 1, ENNReal.ofReal h⁻¹ * Geometric.I θ P τ T E u v h) < ⊤ := by
  obtain ⟨C,hC,hc⟩ := G_bound E
  exact ((tonelli_bound θ hx hy ha E hτ T).trans
    (start_weight_bound θ ha E hτ T μ hC hc)).trans_lt
      (ENNReal.mul_lt_top (by finiteness) (time_finite ha hτ T))

lemma log_density_from_jumps (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ) (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hτ : 0 < τ) :
    ∃ d : ℝ → ℝ, IntegrableOn d (Ioc 0 1) ∧ (∀ h, 0 ≤ d h) ∧
      ∀ᵐ h ∂volume.restrict (Ioc (0:ℝ) 1), I θ P τ T E u v h = ENNReal.ofReal (h*d h) := by
  let r := fun h => ENNReal.ofReal h⁻¹ * I θ P τ T E u v h
  have hm : Measurable r := measurable_id'.inv.ennreal_ofReal.mul
    (mI_direct θ P τ T ha E hx.predictable hy.predictable)
  have hi := (log_integral_finite θ hx hy ha E hτ T).ne
  refine ⟨fun h => (r h).toReal,integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi,
    fun _ => ENNReal.toReal_nonneg,?_⟩
  filter_upwards [ae_lt_top hm hi,ae_restrict_mem measurableSet_Ioc] with h hh ht
  rw [ENNReal.ofReal_mul ht.1.le,ENNReal.ofReal_toReal hh.ne]
  unfold r
  rw [← mul_assoc,← ENNReal.ofReal_mul ht.1.le,mul_inv_cancel₀ ht.1.ne',
    ENNReal.ofReal_one,one_mul]

end Details

end Manuscript

#print axioms Manuscript.Details.log_integral_finite
#print axioms Manuscript.Details.log_density_from_jumps
