import checks.GreedyStep
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

theorem greedy_unique (B K b : ℝ) (propose : Mark → Prop) (S : Finset Mark) :
    ∃! A, Greedy B K b propose S A := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,⟨Finset.Subset.refl _,by simp⟩,fun A h => Finset.Subset.antisymm h.1 (Finset.empty_subset _)⟩
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image Prod.fst hne
    obtain ⟨A,hA,hu⟩ := ih (S.erase p) (Finset.erase_ssubset hp)
    have hpa : p ∉ A := fun h => Finset.notMem_erase p S (hA.1 h)
    let D := if propose p ∧ fees B b A p ≤ K then insert p A else A
    have he : D.erase p = A := by
      unfold D
      split <;> simp [hpa]
    have hd : p ∈ D ↔ propose p ∧ fees B b A p ≤ K := by
      unfold D
      split
      · rename_i h
        exact iff_of_true (Finset.mem_insert_self _ _) h
      rename_i h
      exact iff_of_false hpa h
    refine ⟨D,hA.add_last hp hmax he hd,?_⟩
    intro A' h'
    have he' : A'.erase p = A := hu _ (h'.erase_last hmax)
    ext q
    by_cases eq : q = p
    · subst q
      rw [hd,h'.2 p hp,← fees_erase B b A' (le_refl p.1),he']
    have eq' := Finset.ext_iff.mp (he'.trans he.symm) q
    simpa only [Finset.mem_erase,and_iff_right eq] using eq'

end Marks

end Manuscript

#print axioms Manuscript.Marks.greedy_unique

