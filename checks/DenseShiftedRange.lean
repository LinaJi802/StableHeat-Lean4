import checks.CoreRange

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

theorem dense_coreRange (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t) :
    Dense (coreRange hV : Set Space) := by
  have hp : (coreRange hV)ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    rw [Submodule.mem_bot]
    apply U.injective
    rw [map_zero]
    apply Lp.ext
    refine EventuallyEq.trans (shifted_separates hV hn (Lp.memLp (U z)) ?_)
      (Lp.coeFn_zero ..).symm
    intro φ hφ
    obtain ⟨x,y,hxy,hx,hy⟩ := flat_range hV hφ
    have he := (Submodule.mem_orthogonal _ _).mp hz _ hxy
    rw [inner_add_left,← U.inner_map_map x z,← U.inner_map_map y z,flat_scalar hx .rfl,
      flat_scalar hy .rfl] at he
    exact he
  have he : (coreRange hV).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,hp,Submodule.orthogonal_eq_top_iff]
  exact dense_iff_closure_eq.mpr (by rw [← Submodule.topologicalClosure_coe,he,Submodule.top_coe])

lemma graph_positive (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t)
    (he : (x,y) ∈ relation hV) : 0 ≤ inner ℝ x y := by
  obtain ⟨p,rfl,hp⟩ := (relation_iff hV).mp he
  rw [real_inner_comm,← hp,form_eq,real_inner_self_eq_norm_sq]
  exact add_nonneg (by positivity) (nonnegative_term hV hn _)

lemma graph_bound (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t) {z w : Space}
    (hx : (x,y) ∈ relation hV) (hz : (z,w) ∈ relation hV) :
    dist x z ≤ dist (x+y) (z+w) ∧ dist y w ≤ dist (x+y) (z+w) := by
  have h : (x-z,y-w) ∈ relation hV := (relation hV).sub_mem hx hz
  have hm : ‖x-z‖^2 + ‖y-w‖^2 ≤ ‖x+y-(z+w)‖^2 := by
    rw [show x+y-(z+w) = x-z+(y-w) by abel,norm_add_sq_real]
    linarith only [graph_positive hV hn h]
  simp only [dist_eq_norm]
  constructor <;> nlinarith [norm_nonneg (x+y-(z+w))]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.dense_coreRange
#print axioms Manuscript.Sobolev.graph_positive
#print axioms Manuscript.Sobolev.graph_bound

