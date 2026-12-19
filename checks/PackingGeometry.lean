import checks.GreedyUnique
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

variable {p q : Mark} {S A D : Finset Mark} {B K b : ℝ} {propose : Mark → Prop}

theorem fees_eq (B : ℝ) (hb : 0 ≤ b) (A : Finset Mark) (p : Mark) :
    ENNReal.ofReal (fees B b A p) = ∑ q ∈ A, Selection.price B b q p := by
  rw [fees,ENNReal.ofReal_sum_of_nonneg (f := fun q => b * distance q p ^ (-B)) (fun q _ =>
    mul_nonneg hb (Real.rpow_nonneg (Selection.sep_nn q p) _)),Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q.1 < p.1
  · rw [ite_eq_left h,Selection.price,Selection.yes h,one_mul]; rfl
  rw [ite_eq_right h,Selection.price,Selection.no h,zero_mul]

theorem greedy_packed (hb : 0 ≤ b) (hs : ∀ p ∈ S, (p.1,p.2.1) ∈ area)
    (ht : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) (hg : Greedy B K b propose S A) :
    Selection.Packed B K b A := by
  refine ⟨fun p hp q hq => ht p (hg.1 hp) q (hg.1 hq),fun p hp => ?_,fun p hp => ?_⟩
  · have h := hs p (hg.1 hp)
    exact ⟨h.1,Selection.Randomized.box_space h⟩
  rw [← fees_eq B hb]
  exact ENNReal.ofReal_le_ofReal (((hg.2 p (hg.1 hp)).mp hp).2)

theorem pathwise (a : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) (J : ℕ) : Pathwise a B K J := by
  intro S hs ht f
  refine ⟨greedy_unique _ _ _ _ _,fun A hg p hp R hR => ?_⟩
  have hw : 0 ≤ Scales.grid J ^ power a := (Selection.weight_pos ..).le
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (greedy_packed hw hs ht hg).ball hw hB hK hp hR

end Marks

end Manuscript

#print axioms Manuscript.Marks.fees_eq
#print axioms Manuscript.Marks.greedy_packed
#print axioms Manuscript.Marks.pathwise

