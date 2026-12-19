import checks.ModalDynamics

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
theorem varied_mode (hf : ∀ t, HasDerivAt f (b*f t + g t) t)
    (hg : Continuous g) (s t : ℝ) :
    f t = exp (b*(t-s))*f s + ∫ r in s..t, exp (b*(t-r))*g r := by
  let k (r : ℝ) := exp (b*(t-r))
  have hd (r) : HasDerivAt k (k r * (-b)) r := by
    simpa [k] using! (((hasDerivAt_id' r).const_sub t).const_mul b).exp
  have he (r) : HasDerivAt (fun y => k y * f y) (k r * g r) r := by
    apply ((hd r).mul (hf r)).congr_deriv
    ring
  have hc : Continuous k := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun r _ => he r) ((hc.mul hg).intervalIntegrable _ _)
  rw [show k t = 1 by simp [k],one_mul] at hv
  exact (sub_eq_iff_eq_add'.mp hv.symm)

theorem variation_of_constants (ha : a ∈ Ioo (1:ℝ) 2)
    (he : (z,l • z) ∈ (Sobolev.K ha).graph) (s t : ℝ) :
    inner ℝ z (state ha t) =
      exp ((γ a-l)*(t-s)) * inner ℝ z (state ha s) +
      ∫ r in s..t, exp ((γ a-l)*(t-r)) * inner ℝ z (forcing ha r) :=
  varied_mode (modal_deriv ha he) (drive_continuous ha _) s t

theorem ground_variation (ha : a ∈ Ioo (1:ℝ) 2)
    (he : (z,Lambda a • z) ∈ (Sobolev.K ha).graph) (s t : ℝ) :
    modal ha z t = exp (-decayRate a*(t-s))*modal ha z s +
      ∫ r in s..t, exp (-decayRate a*(t-r)) * drive ha z r := by
  have heq : -decayRate a = γ a - Lambda a := by unfold decayRate ρ γ p; ring
  rw [heq]
  exact variation_of_constants ha he s t

end Projection

end Manuscript

#print axioms Manuscript.Projection.varied_mode
#print axioms Manuscript.Projection.variation_of_constants
#print axioms Manuscript.Projection.ground_variation

