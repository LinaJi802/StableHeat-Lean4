import checks.AbsorbPerturbation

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

lemma lift_conjugate (a B r t : ℝ) (u : SpaceTime) :
    Details.conjugate (rescaled a (lifted B r u) t) =
      fun x => factor B r t * Details.conjugate (rescaled a u t) x := by
  ext x
  unfold Details.conjugate rescaled lifted
  ring

namespace Perturbed
variable (U : Perturbed a L u) (e : ErrorControl a L B r)
include U e

theorem gaussian_decay (ha : a ∈ Ioo (1:ℝ) 2) (hw : Width d D u) (hl : 0 ≤ l) :
    MemLp (Details.conjugate (rescaled a u (exp l))) 2 m ∧
      √(normSq (Details.conjugate (rescaled a u (exp l)))) ≤
        tailFactor d * (exp (B/r)*D) * exp (-ρ a (Lambda a)*l) := by
  have ht := one_le_exp_iff.mpr hl
  let V := U.remove e ha
  have hw' := lifted_width hw B r
  have hz : 0 < factor B r (exp l) := exp_pos _
  have hm : MemLp (Details.conjugate (rescaled a (lifted B r u) (exp l))) 2 m := by
    rw [conjugate_eq (exp_pos _)]
    exact (V.toSubheat.state_mem hw' ht).const_mul _
  have hd := V.log_decay ha hw' hl
  rw [lift_conjugate] at hm hd
  rw [norm_scale,Real.sqrt_mul (sq_nonneg _),sqrt_sq hz.le] at hd
  refine ⟨?_,(le_mul_of_one_le_left (sqrt_nonneg _)
    (factor_range e.coefficient e.rate ht).1).trans hd⟩
  have hh := hm.const_mul (factor B r (exp l))⁻¹
  simp only [← mul_assoc,inv_mul_cancel₀ hz.ne',one_mul] at hh
  exact hh

theorem point_bound (ha : a ∈ Ioo (1:ℝ) 2) (hw : Width d D u) (ht : 1 ≤ t) (x) :
    u t x ≤ (unitFactor a d * exp (B/r)) * D * t^(-(Lambda a+1/2)) := by
  rw [mul_assoc (unitFactor _ _) _ D]
  exact (U.le_lift e ht x).trans ((U.remove e ha).uniform ha (lifted_width hw B r) ht x)

end Perturbed

theorem uniform_estimate (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hd : d ∈ Ioc (1/4:ℝ) (1/2)) :
    ∃ M > 0, ∀ L ≥ c, ∀ D ≥ 0, ∀ u : SpaceTime, Perturbed a L u →
      (∀ x, u 1 x ≤ D * Linear.E d x) →
      ∀ t ≥ 1, ∀ x, u t x ≤ M * D * t^(-(Lambda a+1/2)) := by
  obtain ⟨B,hB,h⟩ := potential_bound ha hc
  refine ⟨unitFactor a d * exp (B/Details.errorRate a),
    mul_pos (unitFactor_pos _ _) (exp_pos _),fun L hL D hD u U hi t ht x => ?_⟩
  exact U.point_bound ⟨hB,Details.error_pos ha,h L hL⟩ ha ⟨hd,hD,hi⟩ ht x

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.lift_conjugate
#print axioms Manuscript.LinearEstimate.Perturbed.gaussian_decay
#print axioms Manuscript.LinearEstimate.Perturbed.point_bound
#print axioms Manuscript.LinearEstimate.uniform_estimate

