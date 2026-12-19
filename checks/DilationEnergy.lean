import checks.DiniEnergy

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

def rescaled (a : ℝ) (u : SpaceTime) (t x : ℝ) := t^(p a) * u t (√t*x)

lemma conjugate_eq (ht : 0 < t) (a) (u : SpaceTime) :
    Details.conjugate (rescaled a u t) =
      fun x => (Form.Z * t^(γ a)) * state u t x := by
  have hz := Form.Z_pos
  have hp := sqrt_pos_of_pos ht
  ext x
  rw [Details.conjugate,rescaled,dilation ht,γ,rpow_sub ht,← sqrt_eq_rpow]
  field_simp

lemma norm_dilation (ht : 0 < t) (a) (u : SpaceTime) :
    √(normSq (Details.conjugate (rescaled a u t))) = Form.Z * t^(γ a) * √(energy u t) := by
  rw [conjugate_eq ht,norm_scale,Real.sqrt_mul (sq_nonneg _),
    sqrt_sq (mul_nonneg Form.Z_pos.le (rpow_nonneg ht.le _))]
  rfl

lemma Subheat.initial_norm (U : Subheat 1 u) (hw : Width d D u) :
    Form.Z * √(energy u 1) ≤ tailFactor d * D := by
  have h := weighted_envelope hw.range.1 hw.nonneg (U.spatial le_rfl).measurable
    (fun x => by rw [abs_of_nonneg (U.nn 1 le_rfl x)]; exact hw.initial x)
  have e : rescaled 2 u 1 = u 1 := by ext x; simp [rescaled]
  have hh := norm_dilation zero_lt_one 2 u
  rw [e,one_rpow,mul_one] at hh
  exact hh ▸ h.2

theorem Killed.weighted_decay (U : Killed a 1 u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hw : Width d D u) (ht : 1 ≤ t) :
    √(normSq (Details.conjugate (rescaled a u t))) ≤
      tailFactor d * D * t^(-ρ a (Lambda a)) := by
  have hp := zero_lt_one.trans_le ht
  rw [norm_dilation hp]
  refine (mul_le_mul_of_nonneg_left (U.norm_decay ha hw ht)
    (mul_nonneg Form.Z_pos.le (rpow_nonneg hp.le _))).trans ?_
  refine le_trans (b := Form.Z * √(energy u 1) * t^(-ρ a (Lambda a))) ?_
    (mul_le_mul_of_nonneg_right (U.toSubheat.initial_norm hw) (rpow_nonneg hp.le _))
  rw [show -ρ a (Lambda a) = γ a + -Lambda a by unfold γ ρ; ring,rpow_add hp]
  exact le_of_eq (by ring)

theorem Killed.log_decay (U : Killed a 1 u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hw : Width d D u) (hl : 0 ≤ l) :
    √(normSq (Details.conjugate (rescaled a u (exp l)))) ≤
      tailFactor d * D * exp (-ρ a (Lambda a) * l) := by
  rw [mul_comm (-ρ _ _),Real.exp_mul]
  exact U.weighted_decay ha hw (one_le_exp_iff.mpr hl)

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.rescaled
#print axioms Manuscript.LinearEstimate.conjugate_eq
#print axioms Manuscript.LinearEstimate.norm_dilation
#print axioms Manuscript.LinearEstimate.Subheat.initial_norm
#print axioms Manuscript.LinearEstimate.Killed.weighted_decay
#print axioms Manuscript.LinearEstimate.Killed.log_decay

