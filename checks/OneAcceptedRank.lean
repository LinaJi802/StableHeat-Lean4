import checks.ConditionAtRank
import checks.FirstMoments

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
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

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

def singleAccepted (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (i : ℕ) :=
  {o : Outcome | occurs a U.j i o.1 ∧ accepted U a d μ B K o.1 o.2 (slot a U.j i o)}

def finished (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (i : ℕ) :=
  (singleAccepted U a d μ B K i).indicator fun o => earned a d μ U.j o.1 (slot a U.j i o)

def initialClaim (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (i : ℕ) :=
  (singleAccepted U a d μ B K i).indicator fun o => U.massAt a d μ o.1 (slot a U.j i o)

lemma singleAccepted_meas (U a d μ B K i) : MeasurableSet (singleAccepted U a d μ B K i) :=
  ((moccurs _ _ _).preimage measurable_fst).inter
    (maccepted _ _ _ _ _ _ measurable_fst measurable_snd (slot_meas _ _ _))

lemma finished_meas (U a d μ B K i) : Measurable (finished U a d μ B K i) :=
  (mearned _ _ _ _ measurable_fst (slot_meas _ _ _)).indicator
    (singleAccepted_meas U a d μ B K i)

lemma initialClaim_meas (U : Rule) (a d μ B K i) : Measurable (initialClaim U a d μ B K i) :=
  (U.mmassAt _ _ _ measurable_fst (slot_meas _ _ _)).indicator
    (singleAccepted_meas U a d μ B K i)

lemma finished_nn (hs : Setup a d μ B K H U) (i) :
    0 ≤ᵐ[sample a] finished U a d μ B K i := by
  filter_upwards [order_at_ranks hs.ha hs.hd.1 μ U.j] with o ho
  by_cases he : o ∈ singleAccepted U a d μ B K i
  · rw [finished,indicator_of_mem he]
    exact (ho i he.1 _).nn
  rw [finished,indicator_of_notMem he]
  exact le_rfl

lemma initialClaim_nn (hs : Setup a d μ B K H U) (i) :
    0 ≤ᵐ[sample a] initialClaim U a d μ B K i := by
  filter_upwards [coins_ok a] with o ho
  by_cases he : o ∈ singleAccepted U a d μ B K i
  · rw [initialClaim,indicator_of_mem he]
    exact (hs.toConditions.gain_pos ho he.2).le
  rw [initialClaim,indicator_of_notMem he]
  exact le_rfl

lemma ofReal_rank (U a d μ B K i) (o : Outcome) (f : World → Mark → ℝ) :
    ENNReal.ofReal ((singleAccepted U a d μ B K i).indicator
      (fun z => f z.1 (slot a U.j i z)) o) = flag (occurs a U.j i o.1) *
      (flag (accepted U a d μ B K o.1 o.2 (slot a U.j i o)) *
        ENNReal.ofReal (f o.1 (slot a U.j i o))) := by
  rw [← mul_assoc,← flag_and]
  change _ = flag (o ∈ singleAccepted U a d μ B K i) * _
  by_cases he : o ∈ singleAccepted U a d μ B K i
  · rw [indicator_of_mem he,yes he,one_mul]
  rw [indicator_of_notMem he,no he,zero_mul,ENNReal.ofReal_zero]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.finished_meas
#print axioms StableHeat.Cut.Ranked.initialClaim_meas
#print axioms StableHeat.Cut.Ranked.finished_nn
#print axioms StableHeat.Cut.Ranked.initialClaim_nn
#print axioms StableHeat.Cut.Ranked.ofReal_rank

