import checks.ScoreProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

/-- Closed admissibility constraints in the product of all readings. -/
def admissible (H : Levels) (η : ℝ) (J : ℕ) :=
  {z : Readings | z.1 ∈ Icc (H.c₁/2) (2*H.c₂) ∧ z.2.1 ≤ 2*H.c₃ ∧
    ∀ i ≤ J, z.2.2 i ≤ η*i + H.C₀ + 1}

lemma closed_admissible (H : Levels) (η : ℝ) (J : ℕ) : IsClosed (admissible H η J) := by
  unfold admissible
  simp only [ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_Icc.preimage continuous_fst)
    (IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (isClosed_iInter fun i => isClosed_iInter fun _ => ?_))
  exact isClosed_le (by fun_prop) continuous_const

theorem score_support (H : Levels) (η : ℝ) (J : ℕ) (h : scoreSpec H η J) :
    tsupport (taper H η J) ⊆ admissible H η J := by
  refine closure_minimal ?_ (closed_admissible ..)
  intro z hz
  exact h.2.2.2 z ((h.2.1 z).1.lt_of_ne (Ne.symm hz))

theorem taper_support (H : Mix.Bounds) (η : ℝ) (J : ℕ) :
    tsupport (Selection.Randomized.taper H η J) ⊆ admissible (levels H) η J := by
  rw [← taper_eq]
  exact score_support _ _ _ (score_spec ..)

end Marks

end Manuscript

#print axioms Manuscript.Marks.closed_admissible
#print axioms Manuscript.Marks.score_support
#print axioms Manuscript.Marks.taper_support

