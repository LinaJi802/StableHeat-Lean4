import checks.OfferIdentification
import checks.QuantilePair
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
variable {n : Measure Mark} {u : Marks.Coins}

theorem massAt_eq (hs : Conditions a d B K U) (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1)
    (hp : accepted U a d μ B K (Cloud.bins a n) u p) :
    massAt (build a) a d μ U.j n p = U.massAt a d μ (Cloud.bins a n) p := by
  have ha := zero_lt_one.trans hs.ha.1
  rw [massAt,credit,hi_eq ha,lo_eq ha,field_eq,(hs.gain hu hp).1]
  rfl

theorem value_eq (hs : Conditions a d B K U)
    (hc : Candidates a U.j (Cloud.bins a n) S) (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1) (μ : State) :
    value U a d μ B K (Cloud.bins a n,u) =
      ∑ p ∈ selected U a d μ B K (Cloud.bins a n) u S, massAt (build a) a d μ U.j n p := by
  rw [hs.value_eq hc hu μ]
  exact Finset.sum_congr rfl fun _ hp => (massAt_eq hs hu (mem_selected.mp hp).2).symm

theorem product_law (hn : IsNoise a P 𝓕 N) :
    MeasurePreserving (Prod.map (bundle hn).extend.config (id : Marks.Coins → Marks.Coins))
      (P.prod Marks.coins) (sample a) :=
  (bundle hn).extend.config_law.prod (MeasurePreserving.id Marks.coins)

end Marks

end Manuscript

#print axioms Manuscript.Marks.massAt_eq
#print axioms Manuscript.Marks.value_eq
#print axioms Manuscript.Marks.product_law

