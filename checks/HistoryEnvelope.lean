import checks.PostMark
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection (relax major major_pos weight weight_pos limitSize limitSize_pos)
open Selection.Randomized (grade_pos widened lowerJump lowerJump_pos Conditions)
variable {a d B K β b c η L x v z R : ℝ} {J i : ℕ} {μ ν : State}
  {U : Selection.Rule} {p q : Mark} {S A : Finset Mark}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}
variable {cStar : ℝ} {H : Mix.Bounds}

def GrowthTest (a β η L cStar : ℝ) (H : Mix.Bounds) :=
  Cut.GrowthBound a β η L (relax H).C₀ (lowerJump a (relax H)) (limitSize a (relax H)) cStar

theorem envelope (B K : ℝ) (hg : GrowthTest a β U.η U.L cStar U.H) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Conditions a d B K U →
      Envelope.{u} (build a) a d U.η U.L β cStar (levels U.H) U.j U.K := by
  filter_upwards [hg U.j U.K U.compact] with d hd hs ν x v z hp
  have ht : Triggered a U ν x v z := hp
  obtain ⟨_,hm,hw,he⟩ := ht.bounds hs
  let D := relax U.H
  have hl : major a D ≤ limitSize a D := le_max_right ..
  have hm₀ := (mul_pos (lowerJump_pos (zero_lt_one.trans hs.ha.1) D)
      (Selection.weight_pos a U.j)).trans_le hm.1
  have hm' := (hm.2.trans (mul_le_of_le_one_right (major_pos ..).le
    (Selection.weight_le hs.ha U.j))).trans hl
  have hx : x ∈ Icc (-limitSize a D) (limitSize a D) :=
    abs_le.mp (hp.1.trans ((by norm_num : (1:ℝ)/4 ≤ 1).trans (le_max_left ..)))
  refine continuation hs.ha hs.hd.1 hm₀ he hw.1 ?_
  exact hd _ ht.pass.2 x hx _
    ⟨hw.1,hw.2.trans (mul_le_mul_of_nonneg_right hl (Selection.weight_pos a U.j).le)⟩
    _ ⟨hm.1,hm'⟩ ht.pass.1.2.2

theorem all_accepted {F : Cutoff.Construction} {H : Levels} {D : Set State}
    (h : Acceptance F a B K η L H J D d μ)
    (he : Envelope.{u} F a d η L β cStar H J D) :
    AllAccepted.{u} F a B K η L H J D d μ β cStar := by
  intro n u S A hs hu hg p hp
  exact he _ _ _ _ ((h n u S A hs hu hg).2 p hp)

end Marks

end Manuscript

#print axioms Manuscript.Marks.GrowthTest
#print axioms Manuscript.Marks.envelope
#print axioms Manuscript.Marks.all_accepted

