import checks.CandidateShell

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

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

def slot (a : ℝ) (j i : ℕ) (o : Outcome) := pick a j i o.1

lemma slot_meas (a j i) : Measurable (slot a j i) := (mpick a j i).comp measurable_fst

/-- Read an ordered pair of distinct candidates. Indices start at zero. -/
def positions (a : ℝ) (j i k : ℕ) (I : Outcome → Mark → Mark → Prop) :=
  {o : Outcome | occurs a j i o.1 ∧ occurs a j k o.1 ∧
    (slot a j i o).1 < (slot a j k o).1 ∧ I o (slot a j i o) (slot a j k o)}

def BorelEvent (I : Outcome → Mark → Mark → Prop) :=
  MeasurableSet {z : Outcome × Mark × Mark | I z.1 z.2.1 z.2.2}

lemma BorelEvent.read {R : Λ → Outcome} (h : BorelEvent I) (ho : Measurable R)
    (hp : Measurable P) (hq : Measurable Q) :
    MeasurableSet {z | I (R z) (P z) (Q z)} :=
  (ho.prodMk (hp.prodMk hq)) h

lemma positions_meas (a j i k) (hm : BorelEvent I) :
    MeasurableSet (positions a j i k I) :=
  ((moccurs a j i).preimage measurable_fst).inter
    (((moccurs a j k).preimage measurable_fst).inter
    ((measurableSet_lt (slot_meas a j i).fst (slot_meas a j k).fst).inter
      (hm.read measurable_id' (slot_meas a j i) (slot_meas a j k))))

structure Early (a : ℝ) (I : Outcome → Mark → Mark → Prop) : Prop where
  borel : BorelEvent I
  fixed : ∀ o p q r, p.1 < q.1 → q.1 < r.1 → (I (insertPoint a o r) p q ↔ I o p q)

def seenPositions (a : ℝ) (j i k : ℕ) (I : Outcome → Mark → Mark → Prop) (t : ℝ) :=
  {o : Outcome | o.1 ∈ seen a j i t ∧ o.1 ∈ seen a j k t ∧
    (pickBy a j i t o.1).1 < (pickBy a j k t o.1).1 ∧ (pickBy a j k t o.1).1 ≤ t ∧
      I o (pickBy a j i t o.1) (pickBy a j k t o.1)}

lemma early_meas (h : Early a I) (j i k t) :
    MeasurableSet (seenPositions a j i k I t) := by
  have hx : Measurable (Prod.fst : Outcome → World) := measurable_fst
  have hi := (pickBy_meas a j i t).comp hx
  have hk := (pickBy_meas a j k t).comp hx
  have hs (n) : MeasurableSet (seen a j n t) := (flow a).le _ _ (seen_read a j n t)
  exact ((hs i).preimage measurable_fst).inter (((hs k).preimage measurable_fst).inter
    ((measurableSet_lt hi.fst hk.fst).inter ((measurableSet_le hk.fst measurable_const).inter
      (h.borel.read measurable_id' hi hk))))

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.positions_meas
#print axioms StableHeat.Cut.Ranked.early_meas

