import checks.ContinuousForcing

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
lemma H_second_cont (ha : a ∈ Ioo (1:ℝ) 2) (t) : Continuous (deriv (deriv (H a t))) := by
  have e : deriv (deriv (H a t)) = fun x =>
      x * deriv (H a t) x + 2 * (StableHeat.W a x * H a t x - killed a (H a t) x) := by
    ext x
    unfold killed generator
    ring
  rw [e]
  exact (continuous_id'.mul (H_diff_two ha t).continuous).add (continuous_const.mul
    (((Sobolev.potential_bound ha).continuous.mul (H_diff ha t).continuous).sub
      (killed_H_cont ha t)))

lemma tested_flux (hφ : SPDE.Test φ) (h₁ : Differentiable ℝ f)
    (h₂ : Differentiable ℝ (deriv f)) (h₃ : Continuous (deriv (deriv f))) :
    (∫ x, x * (deriv φ x*f x - φ x*deriv f x) -
      (deriv (deriv φ) x*f x - φ x*deriv (deriv f) x) ∂m) = 0 := by
  obtain ⟨hφ₀,hφ₁⟩ := contDiff_infty_iff_deriv.mp hφ.1
  obtain ⟨hφ₁',hφ₂⟩ := contDiff_infty_iff_deriv.mp hφ₁
  have hi := (bounded_product hφ₁.continuous h₁.continuous hφ.2.deriv).sub
    (bounded_product hφ.1.continuous h₂.continuous hφ.2)
  have hj := (bounded_product hφ₂.continuous h₁.continuous hφ.2.deriv.deriv).sub
    (bounded_product hφ.1.continuous h₃ hφ.2)
  rw [integral_sub (gaussian_linear hi) hj.integrable,sub_eq_zero]
  apply stein hi hj
  intro x
  apply ((((hφ₁' x).hasDerivAt.mul (h₁ x).hasDerivAt).sub
    ((hφ₀ x).hasDerivAt.mul (h₂ x).hasDerivAt))).congr_deriv
  ring

end Projection

end Manuscript

#print axioms Manuscript.Projection.H_second_cont
#print axioms Manuscript.Projection.tested_flux

