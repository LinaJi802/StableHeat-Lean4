import checks.ScoreExpectation
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection.Randomized
variable {a d B K β b c η L x v z R : ℝ} {J i : ℕ} {μ ν : State}
  {U : Selection.Rule} {p q : Mark} {S A : Finset Mark}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}

theorem expected_mass (hs : Conditions a d B K U)
    (hm : ENNReal.ofReal (b * Selection.rarity a U.j) ≤ scoreMean U a d μ)
    (hi : Integrable (value U a d μ B K) (sample a))
    (he : c ≤ ∫ v, value U a d μ B K v ∂sample a) :
    Expected.{u} (build a) a B K U.η U.L (levels U.H) U.j U.K d μ b c := by
  intro Ω m P hP 𝓕 N hn
  constructor
  · rw [mean_eq U hs.ha hs.hd.1 hn,rho_agrees hs.ha]
    exact hm
  have h := integral_preserved (product_law hn) hi
  exact ⟨_,h.1,he.trans_eq h.2.symm,observed_joint hs hn μ⟩

end Marks

end Manuscript

#print axioms Manuscript.Marks.expected_mass

