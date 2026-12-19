import checks.PrintedClause
import checks.CorrectedEstimate
import checks.AllJointLimits

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

theorem refutation : ¬ Replacement.AsPrinted := by
  intro h
  have hc := Replacement.counterexample
  unfold Replacement.Counterexample at hc
  dsimp only at hc
  obtain ⟨Ω,m,P,hP,𝓕,N,X,v,hn,he,_,hs⟩ := hc
  obtain ⟨T,ht,φ,hf,hk,_,_,⟨I,J,hij,hw⟩,hl⟩ := hs
  exact (hl I J hij).not_ge
    (h _ (by constructor <;> norm_num) _ (by norm_num) _ hn he T
      (zero_le_one.trans ht.1) φ hf hk I J hij hw)

theorem verified : Verified.{u,u'} :=
  ⟨all_by_joint_limit, Replacement.identity, Replacement.corrected, Replacement.counterexample⟩

theorem check_manuscript : CheckManuscript.{u,u'} := ⟨verified,refutation⟩

end Manuscript

#print axioms Manuscript.refutation
#print axioms Manuscript.verified
#print axioms Manuscript.check_manuscript

