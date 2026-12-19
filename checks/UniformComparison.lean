import checks.ActualComparison

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

theorem via_maximum (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) :
    ∃ B > (0:ℝ), ∀ L ≥ c, ErrorControl a L B (Details.errorRate a) := by
  obtain ⟨B,hB,h⟩ := uniform_correction ha hc
  refine ⟨B,hB,fun L hL => ⟨hB,Details.error_pos ha,fun t ht x => ?_⟩⟩
  obtain ⟨hb,hm⟩ := h L hL (log t)
  have ht' := (le_abs_self _).trans ((le_ciSup hb (x/√t)).trans hm.2)
  rw [correction,mul_comm (-Details.errorRate _),exp_mul,exp_log ht] at ht'
  rw [scaled_error ha (hc.le.trans hL) ht,rpow_sub ht,rpow_one,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht' ht.le

theorem by_comparison (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hd : d ∈ Ioc (1/4:ℝ) (1/2)) :
    ∃ M > 0, ∀ L ≥ c, ∀ D ≥ 0, ∀ u : SpaceTime, Perturbed a L u →
      (∀ x, u 1 x ≤ D * Linear.E d x) →
      ∀ t ≥ 1, ∀ x, u t x ≤ M * D * t^(-(Lambda a+1/2)) := by
  obtain ⟨B,hB,h⟩ := via_maximum ha hc
  refine ⟨unitFactor a d * exp (B/Details.errorRate a),
    mul_pos (unitFactor_pos _ _) (exp_pos _),fun L hL D hD u U hi t ht x => ?_⟩
  have S : Setup a L := ⟨ha,hc.trans_le hL⟩
  have hw : Width d D u := ⟨hd,hD,hi⟩
  obtain ⟨w,M⟩ := U.comparison S hw (h _ hL)
  exact M.bound U S hw (h _ hL) ht x

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.via_maximum
#print axioms Manuscript.LinearEstimate.by_comparison

