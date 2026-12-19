import checks.MaximumUnion

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

theorem lemma33_by_maxima : Lemma33.{u} := by
  intro C δ hδ η hη
  refine ⟨prefixAllowance C δ η,by unfold prefixAllowance; positivity,rfl,?_⟩
  intro Ω m P hP D J hd hs
  have he : prefixAllowance C δ η = prefixAllowance |C| δ η := by
    rw [prefixAllowance,prefixAllowance,sq_abs]
  rw [he]
  exact Squares.maximum_union (abs_nonneg C) (fun j hj =>
    ⟨(hd j hj).1,(hd j hj).2.trans (le_abs_self C)⟩) (fun j hj =>
    ⟨(hs j hj).1,(hs j hj).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg _))⟩) hδ hη

end Manuscript

#print axioms Manuscript.lemma33_by_maxima

