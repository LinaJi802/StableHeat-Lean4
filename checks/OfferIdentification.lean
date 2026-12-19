import checks.LeftScore
import checks.PackingGeometry
import checks.SpectralProof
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

lemma list_complete (ha : 0 < a) (hc : Candidates a J (Cloud.bins a n) S)
    (he : ∀ p, Cloud.N (Cloud.bins a n) {p} = 1 → (eligible a J p ↔ closedBand a J p))
    (hr : Cloud.N (Cloud.bins a n) = n) :
    ListOfPoints a J n S := by
  refine ⟨fun p => ?_,fun p hp => ?_,fun _ hp _ hq => hc.time hp hq⟩
  · have eqp : Cloud.N (Cloud.bins a n) {p} = n {p} := congrArg (· {p}) hr
    rw [hc.mem,← eqp]
    exact and_congr_left (he p)
  have h := (hc.hit hp).2
  rw [fullBand_eq ha] at h
  exact h.2

lemma offer_iff (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hg : Cut.Good a d μ (Cloud.bins a n)) (hc : Candidates a U.j (Cloud.bins a n) S)
    (hp : p ∈ S) (u : Marks.Coins) :
    offer U a d μ (Cloud.bins a n) u p ↔
      proposed (build a) a U.η U.L (levels U.H) U.j U.K d μ n u S p := by
  have h := hc.hit hp
  have ht : 0 < p.1 := zero_lt_one.trans_le (box_time h.1).1
  rw [offer,and_iff_right h,chance,ite_eq_left h,proposed,position,hc.index_eq,
    score_eq U (zero_lt_one.trans ha.1) hd hg ht,lambda_agrees ha]
  rfl

theorem chosen (hs : Conditions a d B K U) (hg : Cut.Good a d μ (Cloud.bins a n))
    (hc : Candidates a U.j (Cloud.bins a n) S) (u : Marks.Coins) :
    Chosen (build a) a B K U.η U.L (levels U.H) U.j U.K d μ n u S
      (selected U a d μ B K (Cloud.bins a n) u S) := by
  refine ⟨fun _ hp => (mem_selected.mp hp).1,fun p hp => ?_⟩
  rw [mem_selected,and_iff_right hp,hc.accepted_iff,offer_iff hs.ha hs.hd.1 hg hc hp]
  apply and_congr_right
  intro _
  rw [← ENNReal.ofReal_le_ofReal_iff hs.hK.le,fees_eq B
    (show 0 ≤ Scales.grid U.j ^ power a from (Selection.weight_pos ..).le)]
  rfl

end Marks

end Manuscript

#print axioms Manuscript.Marks.list_complete
#print axioms Manuscript.Marks.offer_iff
#print axioms Manuscript.Marks.chosen

