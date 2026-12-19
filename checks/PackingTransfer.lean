import checks.TriggeredMass
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection (relax major weight weight_pos)
open Selection.Randomized (grade_pos widened lowerJump Conditions)
variable {a d B K β b c η L x v z R : ℝ} {J i : ℕ} {μ ν : State}
  {U : Selection.Rule} {p q : Mark} {S A : Finset Mark}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}

theorem packing_at (hs : Conditions a d B K U)
    (hm : ENNReal.ofReal (b * Selection.rarity a U.j) ≤ Selection.Randomized.scoreMean U a d μ)
    (hi : Integrable (Selection.Randomized.value U a d μ B K) (Selection.Randomized.sample a))
    (he : c ≤ ∫ v, Selection.Randomized.value U a d μ B K v ∂Selection.Randomized.sample a) :
    PackingAt.{u} (build a) a B K U.η U.L (levels U.H) U.j U.K d μ b c
      (lowerJump a (relax U.H)) (major a (relax U.H)) :=
  ⟨hs.hd.1,expected_mass hs hm hi he,
    acceptance _ _ (zero_le_one.trans hs.hB.le) hs.hK.le _ _ _ _ _ _ _,
    fun _ _ _ _ h => Triggered.bounds h hs⟩

theorem tests (ha : a ∈ Ioo (1:ℝ) 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (U : Selection.Rule) :
    Tests a B K U.η (levels U.H) U.j U.K :=
  ⟨score_spec U.H _ _,band_law ha _,U.compact,pathwise _ hB hK _⟩

theorem packing_transfer (ha : a ∈ Ioo (1:ℝ) 2) (hB : 0 ≤ B) (hK : 0 ≤ K)
    {H : Mix.Bounds} (hp : Selection.Randomized.Packing a μ B η L K c b H) :
    Packing.{u} (build a) a B K η L (levels H) μ b c (lowerJump a (relax H))
      (major a (relax H)) := by
  intro j
  obtain ⟨U,hH,hη,hL,hj,h⟩ := hp j
  refine ⟨U.K,?_,?_⟩
  · rw [← hH,← hη,← hj]
    exact tests ha hB hK U
  rw [← hH,← hη,← hL,← hj]
  filter_upwards [h] with d hd
  exact packing_at (b := b) hd.1 (by rw [hj]; exact hd.2.1) hd.2.2.1 hd.2.2.2.1

end Marks

end Manuscript

#print axioms Manuscript.Marks.packing_at
#print axioms Manuscript.Marks.tests
#print axioms Manuscript.Marks.packing_transfer

