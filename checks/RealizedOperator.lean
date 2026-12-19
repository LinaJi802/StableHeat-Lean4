import checks.GeneratorCoreAction
import checks.AdjointRelation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space}

def testAction (hV : Bounded V) (hp : Test φ) : Space :=
  entry (generator_mem hp) + potential hV (entry (test_mem hp))

lemma testAction_eq (hV : Bounded V) (hp : Test φ) :
    ⇑(testAction hV hp) =ᵐ[m] fun t => - Details.generator φ t + V t * φ t := by
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [entry_ae (generator_mem hp),potential_ae hV (entry (test_mem hp)),
    entry_ae (test_mem hp)] with t h₁ h₂ h₃
  simp only [Pi.add_apply,h₁,h₂,h₃]

lemma test_relation (hV : Bounded V) (hp : Test φ) :
    (entry (test_mem hp),testAction hV hp) ∈ relation hV := by
  let p : graph := ⟨corePair hp,core_in_graph (corePair_mem hp)⟩
  refine (relation_iff hV).mpr ⟨p,rfl,fun q => ?_⟩
  rw [testAction,inner_add_left,generator_by_parts hp,form_eq]
  rfl

lemma functional (hV : Bounded V) (z : Space × Space) (hz : z ∈ relation hV) (h : z.1 = 0) :
    z.2 = 0 := by
  refine test_separates (fun {_} hp => ?_)
  have he := symmetric hV (test_relation hV hp)
    (show (z.1,z.2) ∈ relation hV from hz)
  rw [← he,h,inner_zero_right]

def operator (hV : Bounded V) : Space →ₗ.[ℝ] Space := (relation hV).toLinearPMap

lemma operator_graph (hV : Bounded V) : (operator hV).graph = relation hV :=
  (relation hV).toLinearPMap_graph_eq (functional hV)

theorem operator_dense (hV : Bounded V) : Dense ((operator hV).domain : Set Space) := by
  apply dense_of_contains_tests
  intro φ hp
  rw [LinearPMap.mem_domain_iff,operator_graph]
  exact ⟨_,test_relation hV hp⟩

theorem operator_selfadjoint (hV : Bounded V) (hn : ∀ t, 0 ≤ V t) :
    IsSelfAdjoint (operator hV) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have e := LinearPMap.adjoint_graph_eq_graph_adjoint (operator_dense hV)
  rw [operator_graph,relation_adjoint _ hn,← operator_graph] at e
  exact le_antisymm (LinearPMap.le_of_le_graph e.le) (LinearPMap.le_of_le_graph e.ge)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.testAction_eq
#print axioms Manuscript.Sobolev.test_relation
#print axioms Manuscript.Sobolev.functional
#print axioms Manuscript.Sobolev.operator
#print axioms Manuscript.Sobolev.operator_graph
#print axioms Manuscript.Sobolev.operator_dense
#print axioms Manuscript.Sobolev.operator_selfadjoint

