import checks.SuccessAtEveryAge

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

theorem all_literal :
    ∀ᵐ o ∂law a, ∀ i,
      ((law a)[liftValue a (unitEvent (literalSuccess U a d μ B K H i)) |
        throughArrival a U.j i] o ∈
      Icc (lowRate H * liftValue a (initialClaim U a d μ B K i) o)
        (highRate H * liftValue a (initialClaim U a d μ B K i) o)) ∧
      ((law a)[liftValue a (finished U a d μ B K i) | throughArrival a U.j i] o =
        liftValue a (initialClaim U a d μ B K i) o) ∧
      ∀ k l, forget (sample a) o ∈ pairEvent U a d μ B K i k l →
        (law a)[liftValue a (unitEvent (literalJoined U a d μ B K H i k)) | throughArrival a U.j k] o ≤
          rate H a U l * liftValue a (readPair a U.j i k (massNow U a d μ)) o ∧
        ((law a)[liftValue a (finished U a d μ B K i) | information a U.j k] o =
          liftValue a (readPair a U.j i k (massNow U a d μ)) o) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [all_arrivals hs,conditional_actual hs i,
    ae_all_iff.mpr (conditional_actual_pair hs i)] with o ho hi hk
  rw [← hi]
  refine ⟨(ho i).1,(ho i).2.1,fun k l he => ?_⟩
  rw [← hk k]
  exact (ho i).2.2 k l he

theorem short_literal (i k l) :
    let D := shortEvent U a d μ B K H i k l
    let J := liftValue a (unitEvent (literalJoined U a d μ B K H i k))
    let Z := liftValue a (D.indicator (readPair a U.j i k (testedPair U a d μ H l)))
    let R := liftValue a (readPair a U.j i k (pairCapital U a d μ))
    ∀ᵐ o ∂law a, forget (sample a) o ∈ D →
      (law a)[Z | throughArrival a U.j k] o ≤ exp 1 * R o ∧
      (law a)[J | throughArrival a U.j k] o ≤
        pauseFactor H l * (law a)[Z | throughArrival a U.j k] o ∧
      pauseFactor H l * (law a)[Z | throughArrival a U.j k] o ≤
        pauseFactor H l * exp 1 * R o := by
  filter_upwards [early_at_arrival hs i k l,conditional_actual_pair hs i k] with o ho he
  rw [← he]
  exact ho

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.all_literal
#print axioms StableHeat.Cut.Ranked.short_literal

