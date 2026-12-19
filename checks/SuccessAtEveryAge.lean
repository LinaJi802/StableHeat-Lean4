import checks.AllRankHistories
import checks.ActualCandidateFuture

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


def literalSuccess (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i : ℕ) :=
  {o | actualSuccess U a d μ B K H i o}

def literalJoined (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i k : ℕ) :=
  literalSuccess U a d μ B K H i ∩ literalSuccess U a d μ B K H k

lemma literal_equiv (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (U μ B K H) :
    ∀ᵐ o ∂law a, ∀ i, forget (sample a) o ∈ successAt U a d μ B K H i ↔
        forget (sample a) o ∈ literalSuccess U a d μ B K H i :=
  (completion_preserves (sample a)).quasiMeasurePreserving.ae (actual_at_ranks ha hd U μ B K H)

lemma unit_congr (h : ∀ᵐ o ∂law a, forget (sample a) o ∈ A ↔ forget (sample a) o ∈ E) :
    liftValue a (unitEvent A) =ᵐ[law a] liftValue a (unitEvent E) := by
  filter_upwards [h] with o ho
  unfold liftValue unitEvent
  by_cases he : forget (sample a) o ∈ A
  · rw [indicator_of_mem he,indicator_of_mem (ho.mp he)]
  rw [indicator_of_notMem he,indicator_of_notMem (mt ho.mpr he)]

variable (hs : Setup a d μ B K H U)
include hs

lemma conditional_actual (i) :
    (law a)[liftValue a (unitEvent (successAt U a d μ B K H i)) | throughArrival a U.j i]
      =ᵐ[law a]
    (law a)[liftValue a (unitEvent (literalSuccess U a d μ B K H i)) | throughArrival a U.j i] :=
  condExp_congr_ae (unit_congr ((literal_equiv hs.ha hs.hd.1 U μ B K H).mono fun _ h => h i))

lemma conditional_actual_pair (i k) :
    (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | throughArrival a U.j k]
      =ᵐ[law a]
    (law a)[liftValue a (unitEvent (literalJoined U a d μ B K H i k)) | throughArrival a U.j k] :=
  condExp_congr_ae (unit_congr ((literal_equiv hs.ha hs.hd.1 U μ B K H).mono
    fun _ h => and_congr (h i) (h k)))

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.literal_equiv
#print axioms StableHeat.Cut.Ranked.unit_congr
#print axioms StableHeat.Cut.Ranked.conditional_actual
#print axioms StableHeat.Cut.Ranked.conditional_actual_pair

