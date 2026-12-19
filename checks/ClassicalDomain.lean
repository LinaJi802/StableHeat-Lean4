import checks.TestAdjoint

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
theorem symmetry_extension (ha : a ∈ Ioo (1:ℝ) 2)
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (deriv f))
    (h₃ : Continuous (deriv (deriv f))) (hf : ⇑z =ᵐ[m] f)
    (hk : ⇑q =ᵐ[m] killed a f) {u v : Space} (he : (u,v) ∈ (Sobolev.K ha).graph) :
    inner ℝ v z = inner ℝ u q := by
  refine Sobolev.K_test_extension ha
    (P := fun p => inner ℝ p.2 z = inner ℝ p.1 q) ?_ ?_ he
  · exact isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const)
  exact fun _ _ _ hφ hu hv => tests_in_adjoint h₁ h₂ h₃ hf hk hφ hu hv

theorem classical_domain (ha : a ∈ Ioo (1:ℝ) 2)
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (deriv f))
    (h₃ : Continuous (deriv (deriv f))) (hf : ⇑z =ᵐ[m] f)
    (hk : ⇑q =ᵐ[m] killed a f) : (z,q) ∈ (Sobolev.K ha).graph := by
  rw [Sobolev.K,Sobolev.operator_graph,← Sobolev.relation_adjoint (Sobolev.potential_bound ha)
    (fun x => (Sobolev.potential_pos ha x).le),Submodule.mem_adjoint_iff]
  intro u v he
  apply sub_eq_zero.mpr
  exact symmetry_extension ha h₁ h₂ h₃ hf hk (u := u) (v := v)
    (by rw [Sobolev.K,Sobolev.operator_graph]; exact he)

def fieldK (ha : a ∈ Ioo (1:ℝ) 2) (t) := entry (killed_H_mem ha t)
lemma fieldK_ae (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    ⇑(fieldK ha t) =ᵐ[m] killed a (H a t) := entry_ae _

theorem state_in_domain (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    (state ha t,fieldK ha t) ∈ (Sobolev.K ha).graph :=
  classical_domain ha (H_diff ha t) (H_diff_two ha t) (H_second_cont ha t)
    (state_ae ha t) (fieldK_ae ha t)

end Projection

end Manuscript

#print axioms Manuscript.Projection.symmetry_extension
#print axioms Manuscript.Projection.classical_domain
#print axioms Manuscript.Projection.fieldK
#print axioms Manuscript.Projection.fieldK_ae
#print axioms Manuscript.Projection.state_in_domain

