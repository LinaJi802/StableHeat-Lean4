import checks.FiniteCandidateHistory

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


variable (hs : Setup a d μ B K H U)
include hs

lemma joint_at_arrival (i k : ℕ) :
    (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | information a U.j k] =ᵐ[law a]
      (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | throughArrival a U.j k] :=
  full_conditional hs.ha U.j k _ (fun o ho => indicator_of_notMem
    (show o ∉ joined U a d μ B K H i k from fun he => ho he.2.1) _)

theorem early_at_arrival (i k l : ℕ) :
    let D := shortEvent U a d μ B K H i k l
    let J := liftValue a (unitEvent (joined U a d μ B K H i k))
    let Z := liftValue a (D.indicator (readPair a U.j i k (testedPair U a d μ H l)))
    let R := liftValue a (readPair a U.j i k (pairCapital U a d μ))
    ∀ᵐ o ∂law a, forget (sample a) o ∈ D →
      (law a)[Z | throughArrival a U.j k] o ≤ exp 1 * R o ∧
      (law a)[J | throughArrival a U.j k] o ≤
        pauseFactor H l * (law a)[Z | throughArrival a U.j k] o ∧
      pauseFactor H l * (law a)[Z | throughArrival a U.j k] o ≤
        pauseFactor H l * exp 1 * R o := by
  have he := full_conditional hs.ha U.j k
    ((shortEvent U a d μ B K H i k l).indicator
      (readPair a U.j i k (testedPair U a d μ H l)))
    (fun o ho => indicator_of_notMem
      (show o ∉ shortEvent U a d μ B K H i k l from fun hx => ho hx.2.1) _)
  filter_upwards [short_conditional hs i k l,he,joint_at_arrival hs i k] with o hh hz hj
  rw [← hz,← hj]
  exact hh

theorem late_at_arrival (i k l : ℕ) :
    ∀ᵐ o ∂law a, forget (sample a) o ∈ lateEvent U a d μ B K H i k l →
      let t := readPair a U.j i k (massNow U a d μ) (forget (sample a) o)
      let s := (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) |
        throughArrival a U.j k] o
      (H.level l ≤ t → s ≤ highRate H * liftValue a (initialClaim U a d μ B K k) o) ∧
        (t < H.level l → s ≤ 0) := by
  filter_upwards [late_at_rank hs i k l,joint_at_arrival hs i k] with o hh hj ho
  dsimp only
  rw [← hj]
  exact hh ho

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.joint_at_arrival
#print axioms StableHeat.Cut.Ranked.early_at_arrival
#print axioms StableHeat.Cut.Ranked.late_at_arrival

