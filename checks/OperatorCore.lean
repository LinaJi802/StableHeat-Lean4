import checks.DenseShiftedRange

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

theorem operator_approximation (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t)
    (hx : (x,y) ∈ relation hV) :
    ∃ (φ : ℕ → ℝ → ℝ) (hp : ∀ n, Test (φ n)),
      Tendsto (fun n => entry (test_mem (hp n))) atTop (𝓝 x) ∧
      Tendsto (fun n => testAction hV (hp n)) atTop (𝓝 y) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (dense_coreRange hV hn (x+y))
  have hz' (n : ℕ) : ∃ φ : ℝ → ℝ, ∃ hφ : Test φ,
      entry (test_mem hφ) + testAction hV hφ = z n := by
    obtain ⟨w,u,φ,hφ,hw,hu,he⟩ := hz n
    have e : w = entry (test_mem hφ) := Lp.ext (hw.trans (entry_ae _).symm)
    subst w
    have e' : u = testAction hV hφ := sub_eq_zero.mp
      (functional hV _ ((relation hV).sub_mem hu (test_relation hV hφ)) (sub_self _))
    exact ⟨φ,hφ,by rwa [← e']⟩
  choose φ hφ he using hz'
  have hb (n : ℕ) : dist (entry (test_mem (hφ n))) x ≤ dist (z n) (x+y) ∧
      dist (testAction hV (hφ n)) y ≤ dist (z n) (x+y) := by
    rw [← he n]
    exact graph_bound hV hn (test_relation hV (hφ n)) hx
  refine ⟨φ,hφ,Metric.tendsto_nhds.mpr (fun ε hε => ?_),
    Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  · filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
    exact (hb n).1.trans_lt hn
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  exact (hb n).2.trans_lt hn

def operatorTests (hV : Form.Bounded V) : Set (Space × Space) :=
  {z | ∃ φ : ℝ → ℝ, ∃ hφ : Test φ, (entry (test_mem hφ),testAction hV hφ) = z}

/-- Density for the graph norm. This is stronger than density in the form domain. -/
theorem operator_core (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t) :
    closure (operatorTests hV) = ((operator hV).graph : Set (Space × Space)) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (operator_selfadjoint hV hn).isClosed
    rintro _ ⟨φ,hφ,rfl⟩
    rw [operator_graph]
    exact test_relation hV hφ
  rw [operator_graph]
  rintro ⟨x,y⟩ hx
  obtain ⟨φ,hφ,hx',hy'⟩ := operator_approximation hV hn hx
  exact mem_closure_iff_seq_limit.mpr ⟨_,fun n => ⟨φ n,hφ n,rfl⟩,hx'.prodMk_nhds hy'⟩

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.operator_approximation
#print axioms Manuscript.Sobolev.operatorTests
#print axioms Manuscript.Sobolev.operator_core

