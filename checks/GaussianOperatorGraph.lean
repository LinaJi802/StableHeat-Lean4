import checks.FormCost
import Mathlib.Analysis.InnerProductSpace.LinearPMap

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

/-- Graph of the operator associated with the closed Gaussian form. -/
def relation (hV : Bounded V) : Submodule ℝ (Space × Space) where
  carrier := {t | ∃ p : graph, value p = t.1 ∧
    ∀ q : graph, bilinear hV p q = inner ℝ t.2 (value q)}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨p,hp,hp'⟩ ⟨q,hq,hq'⟩
    exact ⟨p + q,by simp only [map_add,hp,hq,Prod.fst_add],fun r => by
      rw [map_add,Prod.snd_add,inner_add_left,← hp',← hq']; rfl⟩
  smul_mem' := by
    rintro c x ⟨p,hp,hp'⟩
    exact ⟨c • p,by simp only [map_smul,hp,Prod.smul_fst],fun r => by
      rw [map_smul,Prod.smul_snd,real_inner_smul_left,← hp']; rfl⟩

lemma relation_iff (hV : Bounded V) :
    (x,y) ∈ relation hV ↔ ∃ p : graph, value p = x ∧
      ∀ q : graph, bilinear hV p q = inner ℝ y (value q) := Iff.rfl

lemma symmetric (hV : Bounded V) {z w : Space}
    (hx : (x,y) ∈ relation hV) (hz : (z,w) ∈ relation hV) :
    inner ℝ y z = inner ℝ x w := by
  obtain ⟨p,rfl,hp⟩ := (relation_iff hV).mp hx
  obtain ⟨q,rfl,hq⟩ := (relation_iff hV).mp hz
  rw [real_inner_comm w _,← hp,← hq,form_symmetric]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.relation
#print axioms Manuscript.Sobolev.relation_iff
#print axioms Manuscript.Sobolev.symmetric

