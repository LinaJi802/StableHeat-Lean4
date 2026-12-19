import checks.CompletedRankClock

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

def insertPoint (a : ℝ) (o : Outcome) (p : Mark) : Outcome := (mark a o.1 p,o.2)

lemma clock_mark (h : atRankTime a j k o < p.1) :
    atRankTime a j k (insertPoint a o p) = atRankTime a j k o := by
  have hi : atRankTime a j k (insertPoint a o p) ≤ atRankTime a j k o :=
    (((clock_read a j k _).2 o.2).2 o.1 p h).mpr (show atRankTime a j k o ≤ _ from le_rfl)
  exact hi.antisymm ((((clock_read a j k _).2 o.2).2 o.1 p (hi.trans_lt h)).mp
    (show atRankTime a j k (insertPoint a o p) ≤ _ from le_rfl))

/-- A representative whose value cannot be changed by adding any
point strictly after the k-th candidate or the end of the box. -/
structure Trace (a : ℝ) (j k : ℕ) (A : Set Outcome) : Prop where
  meas : MeasurableSet A
  after : ∀ o p, atRankTime a j k o < p.1 → (insertPoint a o p ∈ A ↔ o ∈ A)

lemma Trace.past (hA : Trace a j k A) (t : ℝ) :
    MeasurableSet[histories a t] (A ∩ {o | atRankTime a j k o ≤ t}) := by
  have hm := clock_read a j k t
  refine read_event (hA.meas.inter ((histories a).le _ _ hm)) ?_
  intro c w p hp
  have he := (hm.2 c).2 w p hp
  change (mark a w p,c) ∈ A ∧ atRankTime a j k (mark a w p,c) ≤ t ↔
    (w,c) ∈ A ∧ atRankTime a j k (w,c) ≤ t
  change atRankTime a j k (mark a w p,c) ≤ t ↔ atRankTime a j k (w,c) ≤ t at he
  rw [he]
  exact and_congr_left fun hw => hA.after (w,c) p (hw.trans_lt hp)

def nearRecord (a : ℝ) (j k : ℕ) (B : ℚ → Set Outcome) :=
  {o | ∀ r : ℚ, atRankTime a j k o < r → ∃ q : ℚ, atRankTime a j k o < q ∧ q < r ∧ o ∈ B q}

lemma near_meas {V : ℚ → Set Outcome} (hV : ∀ q : ℚ, MeasurableSet[histories a q] (V q))
    (j k : ℕ) : MeasurableSet (nearRecord a j k V) := by
  have hm := clock_meas a j k
  unfold nearRecord
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun r => ?_
  simp only [imp_iff_not_or,ofPred_or,ofPred_exists,ofPred_and]
  refine (measurableSet_lt hm measurable_const).compl.union (MeasurableSet.iUnion fun q => ?_)
  exact (measurableSet_lt hm measurable_const).inter
    ((MeasurableSet.const _).inter ((histories a).le _ _ (hV q)))

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.clock_mark
#print axioms StableHeat.Cut.Ranked.Trace.past
#print axioms StableHeat.Cut.Ranked.near_meas

