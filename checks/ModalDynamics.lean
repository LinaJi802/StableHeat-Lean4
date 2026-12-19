import checks.ClassicalDomain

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
theorem operator_equation (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    tangent ha t = γ a • state ha t - fieldK ha t + forcing ha t := by
  apply Lp.ext
  refine (tangent_ae ha t).trans ?_
  filter_upwards [Lp.coeFn_add (γ a • state ha t - fieldK ha t) (forcing ha t),
    Lp.coeFn_sub (γ a • state ha t) (fieldK ha t),Lp.coeFn_smul (γ a) (state ha t),
    state_ae ha t,fieldK_ae ha t,forcing_ae ha t] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,Pi.add_apply,h₂,Pi.sub_apply,h₃,Pi.smul_apply,smul_eq_mul,h₄,h₅,h₆]
  exact H_equation ha t x

def modal (ha : a ∈ Ioo (1:ℝ) 2) (z : Space) (t : ℝ) := inner ℝ z (state ha t)
def drive (ha : a ∈ Ioo (1:ℝ) 2) (z : Space) (t : ℝ) := inner ℝ z (forcing ha t)

lemma drive_continuous (ha : a ∈ Ioo (1:ℝ) 2) (z : Space) : Continuous (drive ha z) :=
  continuous_const.inner (forcing_continuous ha)

theorem modal_deriv (ha : a ∈ Ioo (1:ℝ) 2)
    (he : (z,l • z) ∈ (Sobolev.K ha).graph) (t) :
    HasDerivAt (modal ha z) ((γ a-l)*modal ha z t + drive ha z t) t := by
  have hm := symmetry_extension ha (H_diff ha t) (H_diff_two ha t) (H_second_cont ha t)
    (state_ae ha t) (fieldK_ae ha t) he
  rw [real_inner_smul_left] at hm
  apply (HasDerivAt.inner ℝ (hasDerivAt_const t z) (strong_evolution ha t)).congr_deriv
  rw [inner_zero_left,add_zero,operator_equation,inner_add_right,inner_sub_right,
    real_inner_smul_right,← hm]
  unfold modal drive
  ring

end Projection

end Manuscript

#print axioms Manuscript.Projection.operator_equation
#print axioms Manuscript.Projection.modal
#print axioms Manuscript.Projection.drive
#print axioms Manuscript.Projection.drive_continuous
#print axioms Manuscript.Projection.modal_deriv

