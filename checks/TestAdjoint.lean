import checks.CompactTestWronskian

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
theorem compact_test_symmetry (hφ : SPDE.Test φ) (h₁ : Differentiable ℝ f)
    (h₂ : Differentiable ℝ (deriv f)) (h₃ : Continuous (deriv (deriv f)))
    (hf : MemLp f 2 m) (hk : MemLp (killed a f) 2 m)
    (hv : MemLp (killed a φ) 2 m) :
    (∫ x, killed a φ x * f x ∂m) = ∫ x, φ x * killed a f x ∂m := by
  have hi : Integrable (fun x => killed a φ x * f x) m := hv.integrable_mul hf
  have hj : Integrable (fun x => φ x * killed a f x) m :=
    (Sobolev.test_mem hφ).integrable_mul hk
  rw [← sub_eq_zero,← integral_sub hi hj]
  refine Eq.trans ?_ ((congrArg (fun y : ℝ => 1/2 * y)
    (tested_flux hφ h₁ h₂ h₃)).trans (mul_zero _))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold killed generator
  ring

lemma tests_in_adjoint
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (deriv f))
    (h₃ : Continuous (deriv (deriv f))) (hf : ⇑z =ᵐ[m] f)
    (hk : ⇑q =ᵐ[m] killed a f) {u v : Space} (hφ : SPDE.Test φ)
    (hu : ⇑u =ᵐ[m] φ) (hv : ⇑v =ᵐ[m] killed a φ) :
    inner ℝ v z = inner ℝ u q := by
  rw [scalar hv hf,scalar hu hk]
  exact compact_test_symmetry hφ h₁ h₂ h₃ ((Lp.memLp _).ae_eq hf)
    ((Lp.memLp _).ae_eq hk) ((Lp.memLp _).ae_eq hv)

end Projection

end Manuscript

#print axioms Manuscript.Projection.compact_test_symmetry
#print axioms Manuscript.Projection.tests_in_adjoint

