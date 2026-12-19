import checks.HistoryEnvelope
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

theorem successful (ha : a ∈ Ioo (1:ℝ) 2) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hp : Selection.Randomized.Packing a μ B η L K c b H)
    (hg : GrowthTest a β η L cStar H) :
    Successful.{u} (build a) a B K η L (levels H) μ b c (lowerJump a (relax H))
      (major a (relax H)) β cStar := by
  intro j
  obtain ⟨U,hH,hη,hL,hj,h⟩ := hp j
  rw [← hH,← hη,← hL] at hg
  rw [← hH,← hη,← hL,← hj]
  refine ⟨U.K,tests ha hB hK U,?_⟩
  filter_upwards [h,envelope.{u} (U := U) B K hg] with d hd he
  have h₁ := packing_at.{u} (b := b) hd.1 (by rw [hj]; exact hd.2.1) hd.2.2.1 hd.2.2.2.1
  have h₂ := he hd.1
  exact ⟨h₁,h₂,all_accepted h₁.2.2.1 h₂⟩

theorem recover_packing {F : Cutoff.Construction} {H : Levels} {cLo cHi : ℝ}
    (h : Successful.{u} F a B K η L H μ b c cLo cHi β cStar) :
    Packing.{u} F a B K η L H μ b c cLo cHi := by
  intro J
  obtain ⟨D,ht,hd⟩ := h J
  exact ⟨D,ht,hd.mono fun _ he => he.1⟩

end Marks

end Manuscript

#print axioms Manuscript.Marks.successful
#print axioms Manuscript.Marks.recover_packing

