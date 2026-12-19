import checks.FormCost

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

def shifted (hV : Bounded V) : graph →L[ℝ] graph →L[ℝ] ℝ :=
  bilinear hV + ((innerSL ℝ (E := Space)).bilinearComp value value : graph →L[ℝ] graph →L[ℝ] ℝ)

lemma shifted_eq (hV : Bounded V) (p q : graph) :
    shifted hV p q = bilinear hV p q + inner ℝ (value p) (value q) := rfl

lemma shifted_coercive (hV : Bounded V) (hn : ∀ t, 0 ≤ V t) :
    IsCoercive (shifted hV) := by
  refine ⟨1/2,by norm_num,fun p => ?_⟩
  rw [mul_assoc,← sq,pair_norm,shifted_eq,form_eq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  linarith only [nonnegative_term hV hn (value p),sq_nonneg ‖value p‖]

theorem resolvent (hV : Bounded V) (hn : ∀ t, 0 ≤ V t) (x : Space) :
    ∃ p : graph, ∀ q : graph, bilinear hV p q = inner ℝ (x - value p) (value q) := by
  have h := shifted_coercive hV hn
  let l : StrongDual ℝ graph := (innerSL ℝ x).comp value
  let u := (InnerProductSpace.toDual ℝ (↥graph)).symm l
  obtain ⟨p,he⟩ := h.continuousLinearEquivOfBilin.surjective u
  refine ⟨p,fun q => ?_⟩
  have hu : inner ℝ u q = inner ℝ x (value q) :=
    congrArg (fun z : StrongDual ℝ graph => z q)
      ((InnerProductSpace.toDual ℝ (↥graph)).apply_symm_apply l)
  have hh := h.continuousLinearEquivOfBilin_apply p q
  rw [he,hu,shifted_eq] at hh
  rw [inner_sub_left]
  exact eq_sub_of_add_eq hh.symm

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.shifted_coercive
#print axioms Manuscript.Sobolev.resolvent

