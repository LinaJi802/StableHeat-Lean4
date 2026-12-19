import checks.SimultaneousApproximation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
theorem test_separates {x : Space}
    (he : ∀ {φ : ℝ → ℝ} (hφ : Test φ), inner ℝ (entry (test_mem hφ)) x = 0) :
    x = 0 := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp x).integrable (by norm_num)).locallyIntegrable ?_
  intro φ hc hk
  have hp : Test φ := ⟨hc,hk⟩
  simp only [smul_eq_mul]
  rw [← scalar (entry_ae (test_mem hp)) (EventuallyEq.rfl (f := ⇑x))]
  exact he hp

theorem dense_of_contains_tests (S : Submodule ℝ Space)
    (h : ∀ {φ : ℝ → ℝ} (hφ : Test φ), entry (test_mem hφ) ∈ S) :
    Dense (S : Set Space) := by
  have hp : Sᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    exact test_separates (fun {_} hφ =>
      (Submodule.mem_orthogonal S x).mp hx _ (h hφ))
  have he : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,hp,Submodule.orthogonal_eq_top_iff]
  exact dense_iff_closure_eq.mpr (by rw [← Submodule.topologicalClosure_coe,he,Submodule.top_coe])

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.test_separates
#print axioms Manuscript.Sobolev.dense_of_contains_tests

