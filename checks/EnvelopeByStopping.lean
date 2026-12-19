import checks.JointTests
import checks.TrialGrowthByStopping
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

open Marks
open Selection (relax major major_pos limitSize limitSize_pos)
open Selection.Randomized (lowerJump lowerJump_pos)

theorem proposition43_by_stopping : Proposition43.{u} := by
  intro a ha hl
  refine ⟨build a,regular ha,?_⟩
  intro μ hμ B hB β hβ
  have h₁ : 1 < B := by
    have hp : 1 < power a := one_lt_p ha
    linarith [hB.1]
  rw [Projection.raw_rho ha] at hB
  rw [Projection.raw_lambda ha] at hl
  have hr := (growth_range_by_pairing ha hl).2
  filter_upwards [self_mem_nhdsWithin,Cut.growth_by_stopping ha hr hβ] with η hη hg
  filter_upwards [hg,Selection.Randomized.packing_by_conditioning ha hl hμ h₁ hB.2
    (show 0 < η from hη)] with L hg' hL
  obtain ⟨K,hK,c,hc,b,hb,H,_,hp⟩ := hL
  obtain ⟨z,hz,he⟩ := hg' _ (relax H).p₀.le _
    (lowerJump_pos (zero_lt_one.trans ha.1) (relax H)) _ (limitSize_pos a (relax H)).le
  exact ⟨K,hK,c,hc,b,hb,lowerJump a (relax H),lowerJump_pos (zero_lt_one.trans ha.1) _,
    major a (relax H),major_pos ..,z,hz,levels H,
    successful ha (zero_lt_one.trans h₁).le hK.le hp he⟩


end Manuscript

#print axioms Manuscript.proposition43_by_stopping

