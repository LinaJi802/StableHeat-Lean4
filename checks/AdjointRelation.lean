import checks.GaussianOperatorGraph
import checks.ShiftedGaussianForm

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

lemma symmetric_inclusion (hV : Bounded V) : relation hV ≤ (relation hV).adjoint := by
  rintro ⟨x,y⟩ h
  rw [Submodule.mem_adjoint_iff]
  exact fun _ _ he => sub_eq_zero.mpr (symmetric hV he h)

lemma solve_shift (hV : Bounded V) (hn : ∀ t, 0 ≤ V t) (z : Space) :
    ∃ x y : Space, (x,y) ∈ relation hV ∧ x + y = z := by
  obtain ⟨p,hp⟩ := resolvent hV hn z
  exact ⟨value p,z - value p,(relation_iff hV).mpr ⟨p,rfl,hp⟩,add_sub_cancel _ _⟩

lemma adjoint_zero (hV : Bounded V) (hn : ∀ t, 0 ≤ V t)
    (he : (x,-x) ∈ (relation hV).adjoint) : x = 0 := by
  obtain ⟨u,v,h,hx⟩ := solve_shift hV hn x
  have h₀ := (Submodule.mem_adjoint_iff _ _).mp he _ _ h
  change inner ℝ v x - inner ℝ u (-x) = 0 at h₀
  rw [inner_neg_right,sub_neg_eq_add,add_comm,← inner_add_left,hx] at h₀
  exact inner_self_eq_zero.mp h₀

theorem relation_adjoint (hV : Bounded V) (hn : ∀ t, 0 ≤ V t) :
    (relation hV).adjoint = relation hV := by
  refine le_antisymm ?_ (symmetric_inclusion hV)
  rintro ⟨x,y⟩ hx
  obtain ⟨u,v,h,he⟩ := solve_shift hV hn (x+y)
  have hh : (x-u,y-v) ∈ (relation hV).adjoint :=
    (relation hV).adjoint.sub_mem hx (symmetric_inclusion hV h)
  have hd : y-v = -(x-u) := by
    rw [← add_eq_zero_iff_eq_neg,show y - v + (x - u) = x + y - (u + v) by abel,he,sub_self]
  rw [hd] at hh
  have hu := sub_eq_zero.mp (adjoint_zero hV hn hh)
  subst u
  rw [add_left_cancel he] at h
  exact h

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.symmetric_inclusion
#print axioms Manuscript.Sobolev.solve_shift
#print axioms Manuscript.Sobolev.adjoint_zero
#print axioms Manuscript.Sobolev.relation_adjoint

