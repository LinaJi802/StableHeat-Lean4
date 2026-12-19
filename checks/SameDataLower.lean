import checks.SameDataStatement
import checks.ConcreteGapProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement

theorem factor_one_iff : ValidFactor.{0} 1 ↔ AsPrinted := by
  simp only [ValidFactor,AsPrinted,one_mul]

theorem necessary_factor : NecessaryFactor := by
  intro K hk
  obtain ⟨Ω,m,P,hP,𝓕,N,B,I,J,hn,hB,hIJ,hgap,_⟩ := simultaneous_failure
  let d := (1:ℝ)/100000000
  have hd : 0 < d := by unfold d; norm_num
  obtain ⟨he,hb,_,hg,_⟩ := hgap d ⟨hd,le_rfl⟩
  have hh := hk (3/2) (by constructor <;> norm_num) d hd atom hn
    ((hB hn atom).1 d hd).1 (1/1000000) (by norm_num) profile
    (explicit_gap.{0,0}).1.1 (explicit_gap.{0,0}).1.2.1 _ _ (hIJ d hd).1 (hIJ d hd).2
  rw [he] at hh
  exact lt_of_mul_lt_mul_right (hg.trans_le hh) hb.le

theorem not_one : ¬ ValidFactor.{0} 1 := by
  exact fun hk => (by norm_num : ¬ (1001:ℝ)/1000 < 1) (necessary_factor 1 hk)

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.factor_one_iff
#print axioms Manuscript.Replacement.necessary_factor
#print axioms Manuscript.Replacement.not_one

