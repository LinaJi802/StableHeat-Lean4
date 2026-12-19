import checks.ChainFactor

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

def jumps (S : Finset Mark) (z : Mark → ℝ) (t : ℝ) :=
  ∑ p ∈ S, if p.1 ≤ t then z p else 0

def changeAt (S : Finset Mark) (z : Mark → ℝ) (p : Mark) :=
  exp (-jumps S z p.1) * (1 - exp (z p))

/-- Telescoping with the *post*-jump exponential makes the summand measurable on
the full Poisson configuration, including the point at which it is evaluated. -/
theorem telescope (S : Finset Mark) (z : Mark → ℝ) (t : ℝ)
    (hu : InjOn Prod.fst (S : Set Mark)) :
    exp (-jumps S z t) = 1 + ∑ p ∈ S, if p.1 ≤ t then changeAt S z p else 0 := by
  classical
  induction S using Finset.induction_on_max_value (fun p : Mark => p.1) with
  | empty => simp [jumps]
  | insert p S hp hmax ih =>
    have sub : (S : Set Mark) ⊆ ↑(insert p S : Finset Mark) := by
      intro x hx
      exact Finset.mem_insert_of_mem hx
    specialize ih (hu.mono sub)
    have hs : (∑ q ∈ S, if q.1 ≤ t then changeAt (insert p S) z q else 0) =
        ∑ q ∈ S, if q.1 ≤ t then changeAt S z q else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hn : ¬p.1 ≤ q.1 := fun h =>
        hp ((hu (Finset.mem_insert_self _ _) (sub hq) (le_antisymm h (hmax q hq))).symm ▸ hq)
      simp only [changeAt, jumps, Finset.sum_insert hp, ite_eq_right hn, zero_add]
    rw [Finset.sum_insert hp,hs,← add_assoc, add_right_comm,← ih]
    have ins : ∀ v, jumps (insert p S) z v =
        (if p.1 ≤ v then z p else 0) + jumps S z v := by
      intro v
      rw [jumps, Finset.sum_insert hp]; rfl
    rw [ins]
    by_cases h : p.1 ≤ t
    · have same : jumps S z t = jumps S z p.1 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [ite_eq_left (hmax q hq), ite_eq_left ((hmax q hq).trans h)]
      rw [ite_eq_left h, ite_eq_left h, changeAt, ins, ite_eq_left le_rfl, same, mul_sub, mul_one,
        ← exp_add, show -(z p + jumps S z p.1) + z p = -jumps S z p.1 by ring]
      ring
    · rw [ite_eq_right h, ite_eq_right h, zero_add, add_zero]

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.telescope

