import checks.LinearPerturbation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

/-- Equality in lines 765–768 for t = physical time + η. -/
theorem undo_log {t H : ℝ} (ht : 0 < t) (hH : 0 < H) (a C D : ℝ) :
    C*D*t^(-p a)*exp (-decayRate a*log (t/H)) =
      C*D*H^(ρ a (Lambda a))*t^(-Lambda a - 1/2) := by
  rw [mul_comm (-decayRate a),exp_mul,exp_log (div_pos ht hH),div_rpow ht.le hH.le,
    rpow_neg hH.le,div_inv_eq_mul]
  rw [show -Lambda a - 1/2 = -p a + -decayRate a by unfold decayRate ρ; ring,rpow_add ht]
  unfold decayRate
  ring

/-- The same integrable envelope covers every admissible initial mass. -/
theorem error_majorant {a c : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ u ≥ c, ∀ l x : ℝ,
      |perturbation a (u*exp (l*γ a)) x| ≤ g l := by
  obtain ⟨C,_,h⟩ := linear_error ha hc
  refine ⟨fun l => C*exp (-errorRate a*l),
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (error_pos ha)) 0).const_mul C,?_⟩
  intro u hu l x
  rw [abs_of_nonneg (h u hu l x).1]
  exact (h u hu l x).2

end Details

end Manuscript

#print axioms Manuscript.Details.undo_log
#print axioms Manuscript.Details.error_majorant

