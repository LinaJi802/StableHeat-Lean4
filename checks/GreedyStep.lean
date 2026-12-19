import checks.GreedyStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

variable {p q : Mark} {S A D : Finset Mark} {B K b : ℝ} {propose : Mark → Prop}

lemma fees_erase (B b : ℝ) (A : Finset Mark) (hp : q.1 ≤ p.1) :
    fees B b (A.erase p) q = fees B b A q := by
  have h : ((A.erase p).filter fun r => r.1 < q.1) = (A.filter fun r => r.1 < q.1) := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun hr => ⟨hr.1.2,hr.2⟩,fun hr => ⟨⟨fun he => (hr.2.trans_le hp).ne
      (congrArg Prod.fst he),hr.1⟩,hr.2⟩⟩
  rw [fees,fees,h]

lemma Greedy.erase_last (h : Greedy B K b propose S A)
    (hmax : ∀ q ∈ S, q.1 ≤ p.1) :
    Greedy B K b propose (S.erase p) (A.erase p) := by
  refine ⟨Finset.erase_subset_erase _ h.1,fun q hq => ?_⟩
  obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hq
  rw [Finset.mem_erase,and_iff_right hne,fees_erase _ _ _ (hmax q hs),h.2 q hs]

lemma Greedy.add_last (h : Greedy B K b propose (S.erase p) A) (hp : p ∈ S)
    (hmax : ∀ q ∈ S, q.1 ≤ p.1) (he : D.erase p = A)
    (hd : p ∈ D ↔ propose p ∧ fees B b A p ≤ K) : Greedy B K b propose S D := by
  constructor
  · intro q hq
    by_cases e : q = p
    · exact e.symm ▸ hp
    have hn : q ∈ A := he ▸ Finset.mem_erase.mpr ⟨e,hq⟩
    exact (Finset.mem_erase.mp (h.1 hn)).2
  intro q hq
  rw [← fees_erase _ _ _ (hmax q hq),he]
  by_cases e : q = p
  · subst q; exact hd
  have ht := h.2 q (Finset.mem_erase.mpr ⟨e,hq⟩)
  rwa [← he,Finset.mem_erase,and_iff_right e,he] at ht

end Marks

end Manuscript

#print axioms Manuscript.Marks.fees_erase
#print axioms Manuscript.Marks.Greedy.erase_last
#print axioms Manuscript.Marks.Greedy.add_last

