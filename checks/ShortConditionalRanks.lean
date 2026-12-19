import checks.RankedConditionalEvents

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


lemma tested_int (i k l) :
    Integrable (valued a U.j i k (closeClass U a d μ B K H l)
      (testedPair U a d μ H l)) (sample a) :=
  LiftBound.integrable (real_pair (product_bound hs l) i k)
    (valued_meas _ _ _ _ (close_early ..).borel (tested_meas ..))
    (tested_nn hs i k l _) (capital_int hs i k (close_early ..) (fun _ _ _ h => h.2.2))

/-- The tested product is extended by zero outside the short class, an event
known at the conditioning time. Its conditional expectation on the class
therefore does not depend on this extension. -/
theorem short_conditional (i k l : ℕ) :
    let D := shortEvent U a d μ B K H i k l
    let J := liftValue a (unitEvent (joined U a d μ B K H i k))
    let Z := liftValue a (D.indicator (readPair a U.j i k (testedPair U a d μ H l)))
    let R := liftValue a (readPair a U.j i k (pairCapital U a d μ))
    ∀ᵐ o ∂law a, forget (sample a) o ∈ D →
      (law a)[Z | information a U.j k] o ≤ exp 1 * R o ∧
      (law a)[J | information a U.j k] o ≤
        pauseFactor H l * (law a)[Z | information a U.j k] o ∧
      pauseFactor H l * (law a)[Z | information a U.j k] o ≤
        pauseFactor H l * exp 1 * R o := by
  have h := close_early U a d μ B K H l
  have he : ∀ o p q, closeClass U a d μ B K H l o p q → approvals U a d μ B K o p q :=
    fun _ _ _ h => h.2.2
  have hm := valued_meas a U.j i k h.borel (tested_meas U a d μ H l)
  have hb := LiftBound.conditional (real_pair (product_bound hs l) i k)
    (exp_pos _).le hm (valued_meas _ _ _ _ h.borel (pairCapital_read ..).borel)
    (tested_nn hs i k l _) (capital_nn hs i k he) (capital_int hs i k h he)
  rw [capital_at_stop hs i k h he] at hb
  have hc := condition_success (real_success (short_bound hs l) i k)
    (pauseFactor_pos ..).le (short_meas ..) (joined_meas _ _ _ _ _ _ _ _ hs.hj)
    (short_known hs.ha ..) hm (tested_nn hs i k l _) (tested_int hs i k l)
  filter_upwards [hb,hc] with o ho ho' hd
  dsimp only [liftValue,valued] at ho
  unfold shortEvent at hd
  rw [indicator_of_mem hd] at ho
  exact ⟨ho,ho' hd,(mul_le_mul_of_nonneg_left ho (pauseFactor_pos H l).le).trans_eq
    (mul_assoc ..).symm⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.tested_int
#print axioms StableHeat.Cut.Ranked.short_conditional

