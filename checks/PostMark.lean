import checks.FutureEnvelope
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Ordered
variable {a d B K β b c η L x v z R : ℝ} {J i : ℕ} {μ ν : State}
  {U : Selection.Rule} {p q : Mark} {S A : Finset Mark}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}
variable {r w cStar : ℝ} {X₀ Y₀ : State}

theorem continuation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hp : 0 < credit a J v z)
    (he : jump a d v (hi a J z) - jump a d v (lo a J z) = credit a J v z)
    (hn : 0 ≤ jump a d v (lo a J z))
    (h : let Y := Cut.place ν x (jump a d v (lo a J z))
         let X := Cut.place ν x (jump a d v (lo a J z) + credit a J v z)
         IsProbabilityMeasure (Cut.biased a d X Y (credit a J v z)) ∧
           Growth.Likely (Cut.biased a d X Y (credit a J v z)) (1/5)
             (Growth.LowerPath (Cut.excess a d X Y) J β cStar)) :
    Continuation.{u} (build a) a d β cStar J ν x v z := by
  let Y := Cut.place ν x (jump a d v (lo a J z))
  let X := Cut.place ν x (jump a d v (lo a J z) + credit a J v z)
  have hx : X = Cut.place Y x (credit a J v z) := (Cut.place_twice ν x hn hp.le).symm
  refine ⟨hp,X,Y,?_,Cut.place_raw ..,?_,?_,future ha hd ?_ h.1 h.2⟩
  · unfold X
    rw [show jump a d v (lo a J z) + credit a J v z = jump a d v (hi a J z)
      by linarith only [he],Cut.place_raw]
  · rw [hx,Cut.place_raw]
  · change SPDE.mass X - SPDE.mass Y = _
    rw [hx,Cut.place_mass _ _ hp.le,add_sub_cancel_left]
  change (Y : Measure ℝ) ≤ (X : Measure ℝ)
  rw [hx]; exact Cut.place_le Y x _

end Marks

end Manuscript

#print axioms Manuscript.Marks.continuation

