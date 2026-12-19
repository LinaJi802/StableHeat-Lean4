import checks.PackingByConditioning
import checks.PackingTransfer
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

open Marks
open Selection (relax major major_pos)
open Selection.Randomized (lowerJump lowerJump_pos)

theorem lemma35_by_conditioning : Lemma35.{u} := by
  intro a ha hl
  refine ⟨build a,regular ha,?_⟩
  intro μ hμ B hB η hη
  have h₁ : 1 < B := by
    have hp : 1 < power a := one_lt_p ha
    linarith [hB.1]
  rw [rho_agrees ha] at hB
  rw [lambda_agrees ha] at hl
  filter_upwards [Selection.Randomized.packing_by_conditioning ha hl hμ h₁ hB.2 hη] with L hL
  obtain ⟨K,hK,c,hc,b,hb,H,_,hp⟩ := hL
  refine ⟨K,hK,c,hc,b,hb,lowerJump a (relax H),lowerJump_pos (zero_lt_one.trans ha.1) _,
    major a (relax H),major_pos ..,levels H,?_⟩
  exact packing_transfer ha (zero_lt_one.trans h₁).le hK.le hp

end Manuscript

#print axioms Manuscript.lemma35_by_conditioning


