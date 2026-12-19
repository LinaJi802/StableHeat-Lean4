import checks.LinearStatement
import checks.SpectralProof
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat


theorem lemma24 : Lemma24 := by
  intro a ha c hc c' hc'
  obtain ⟨C,hC,hl⟩ := linear ha hc hc'.1
  refine ⟨C,hC,?_⟩
  intro s hs η hη H hH L hL V hV D Z X XX T hZ hd hn hb hr hi t ht
  have hP : 0 < H := by rw [hH]; exact add_pos_of_pos_of_nonneg hs hη
  have hL' : 0 ≤ L := nonneg_of_mul_nonneg_left (hc.le.trans hL) (rpow_pos_of_pos hP _)
  have he := (positive_point ha L hL').2.2 V hV
  let h : Heat.ClassicalHeat s Z := ⟨X,XX,T,hZ,fun r h x => (hd r h x).1,
    fun r h x => (hd r h x).2.1,fun r h x => (hd r h x).2.2⟩
  have hm := hl s hs η hη H hH L hL D Z h hn hb (fun r h' x => by
    change T r x - 1/2*XX r x ≤ _
    have hv := hr r h' x
    rw [he _ (add_pos_of_pos_of_nonneg (hs.trans h') hη)] at hv
    linarith only [hv]) hi t ht
  rw [rho_agrees ha,lambda_agrees ha]
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x,rfl⟩
  exact hm x

end Manuscript

#print axioms Manuscript.lemma24

