import checks.PotentialTails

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
lemma bounded_W (ha : a ∈ Ioo (1:ℝ) 2) : Form.Bounded (StableHeat.W a) := by
  rw [W_eq ha]
  exact profile_bounded _ (Shooting.canonical_even ha)

lemma strict_cost (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2)
    (hab : a < b) (h : Form.H1 f v) (hf : ∀ x, 0 < f x) :
    Form.cost (StableHeat.W b) f v < Form.cost (StableHeat.W a) f v := by
  have h₁ := integrable_cost (bounded_W ha) h.f_mem h.v_mem
  have h₂ := integrable_cost (bounded_W hb) h.f_mem h.v_mem
  let D := integrand (StableHeat.W a) f v - integrand (StableHeat.W b) f v
  have hD (x) : 0 < D x := by
    simp only [D,Pi.sub_apply,integrand,sub_pos,add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_right (ordered_W ha hb hab x) (pow_pos (hf x) 2)
  have he : Function.support D = univ := Set.eq_univ_of_forall (fun x => (hD x).ne')
  rw [Form.cost,Form.cost,← sub_pos,← integral_sub h₁ h₂]
  apply (integral_pos_iff_support_of_nonneg (f:=D) (fun x => (hD x).le) (h₁.sub h₂)).mpr
  rw [he,measure_univ]
  exact zero_lt_one

theorem trial_bound (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2)
    (hab : a < b) :
    ∃ f v, Form.H1 f v ∧ normSq f = 1 ∧ (∀ x, 0 < f x) ∧
      Lambda b ≤ Form.cost (StableHeat.W b) f v ∧
      Form.cost (StableHeat.W b) f v < Form.cost (StableHeat.W a) f v ∧
      Form.cost (StableHeat.W a) f v = Lambda a := by
  obtain ⟨f,v,h,hf,he,hp,_⟩ := (ground_simple ha).2
  exact ⟨f,v,h,hf,hp,(ground_simple hb).1.2 ⟨f,v,h,hf,rfl⟩,strict_cost ha hb hab h hp,he⟩

theorem strict_by_trial : StrictAntiOn Lambda (Ioo (1:ℝ) 2) := by
  intro a ha b hb hab
  obtain ⟨_,_,_,_,_,h,h',e⟩ := trial_bound ha hb hab
  exact (h.trans_lt h').trans_eq e

end Projection

end Manuscript

#print axioms Manuscript.Projection.bounded_W
#print axioms Manuscript.Projection.strict_cost
#print axioms Manuscript.Projection.trial_bound
#print axioms Manuscript.Projection.strict_by_trial
