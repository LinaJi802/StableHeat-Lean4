import checks.ClippedLoss

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {s t r l T ε K C : ℝ} {U V : Track Ω} {W : Ω → ℝ} {A : Set Ω}
open Growth.Sampling Grid
variable {a b c d : ℝ} {N : Noise a P ℱ} {F G : Edges Ω} {D J : Fee Ω} {q : ℕ → ℝ}
variable {H : ℝ → Set Ω} {k : ℝ} {I : Fee Ω}

/-- No continuous loss remains if all compact regions have pure controls. -/
theorem accounted_loss (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s W) (hn : ∀ w, 0 ≤ W w)
    (hm : MarkReal ℱ D) (hd : ∀ z, 0 ≤ D z) (hL : AtPoints P N s t (costEdge U V) D)
    {S : ℕ → ℝ → Set Ω} (hS : ∀ n, Antitone (S n))
    (hA : ∀ n r, MeasurableSet[ℱ r] (S n r))
    (he : ∀ r, ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ S n r)
    (hb : ∀ n, ∃ K ≥ 0, ∀ᶠ k : ℕ in atTop, WithinBudget P N s t W U V (S n) K k) :
    bill P a s t W D = priced P U V W s - priced P U V W t := by
  refine le_antisymm (marked_cost h g hs hst ht hw hn hm hd hL).2 ?_
  rw [← (expected_loss h g hs hst ht hw).2,cost_difference h g hs hst ht hw]
  have h₁ := indicator_limit (balance_int h g ⟨hs.trans hst,ht⟩) (hw.later hst)
    (S := fun n => S n t) (fun n => hA n t) (he t)
  have h₂ := indicator_limit (balance_int h g ⟨hs,hst.trans_lt ht⟩) hw
    (S := fun n => S n s) (fun n => hA n s) (he s)
  refine le_of_tendsto (h₁.sub h₂) (.of_forall fun n => ?_)
  obtain ⟨K,hK,hc⟩ := hb n
  exact clipped_loss h g hs hst ht hw hn hm hd hL (hS n) (hA n) hK hc

lemma equal_start {H : Track Ω} (h : ∀ᵐ w ∂P, H 0 w = c)
    :
    cash P (fun _ => 1) H 0 = c := by
  simp only [cash,one_mul]
  exact (integral_congr_ae h).trans (by simp)

end Details

end Manuscript

#print axioms Manuscript.Details.accounted_loss
#print axioms Manuscript.Details.equal_start

