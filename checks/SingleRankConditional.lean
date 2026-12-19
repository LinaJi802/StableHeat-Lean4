import checks.AcceptedMassReading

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


theorem paid_conditional (i) :
    (law a)[liftValue a (finished U a d μ B K i) | information a U.j i] =ᵐ[law a]
      liftValue a (initialClaim U a d μ B K i) := by
  have hu : LiftBound a U.j i (finished U a d μ B K i) (initialClaim U a d μ B K i) 1 := by
    intro A hA
    rw [one_paid hs hA,ENNReal.ofReal_one,one_mul]
  have hv : LiftBound a U.j i (initialClaim U a d μ B K i) (finished U a d μ B K i) 1 := by
    intro A hA
    rw [one_paid hs hA,ENNReal.ofReal_one,one_mul]
  have he := hu.conditional zero_le_one (finished_meas ..) (initialClaim_meas ..)
    (finished_nn hs i) (initialClaim_nn hs i) (initialClaim_int hs i)
  have hf := hv.conditional zero_le_one (initialClaim_meas ..) (finished_meas ..)
    (initialClaim_nn hs i) (finished_nn hs i) (finished_int hs i)
  rw [initial_at_stop hs i] at he hf
  filter_upwards [he,hf] with o ho ho'
  exact le_antisymm (ho.trans_eq (one_mul _)) (ho'.trans_eq (one_mul _))

/-- The two-sided one-mark estimate as a conditional probability given the
completed history at the candidate. Both bounds vanish off acceptance. -/
theorem single_conditional (i) :
    ∀ᵐ o ∂law a, (law a)[liftValue a (unitEvent (successAt U a d μ B K H i)) |
        information a U.j i] o ∈
      Icc (lowRate H * liftValue a (initialClaim U a d μ B K i) o)
        (highRate H * liftValue a (initialClaim U a d μ B K i) o) := by
  let Z := fun o => lowRate H * initialClaim U a d μ B K i o
  let Y := unitEvent (successAt U a d μ B K H i)
  have hl := (lowRate_pos H).le
  have hm := successAt_meas a d μ B K H i hs.hj
  have hu : LiftBound a U.j i Y (initialClaim U a d μ B K i) (highRate H) :=
    fun hA => (one_hit hs hA).2
  have hv : LiftBound a U.j i Z Y 1 := by
    intro A hA
    simp only [Z,ENNReal.ofReal_mul hl,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_one,one_mul]
    exact (one_hit hs hA).1
  have hn : 0 ≤ᵐ[sample a] Z := (initialClaim_nn hs i).mono fun _ h => mul_nonneg hl h
  have he := hu.conditional (highRate_pos H).le (unit_meas hm) (initialClaim_meas ..)
    (unit_nn ..) (initialClaim_nn hs i) (initialClaim_int hs i)
  have hf := hv.conditional zero_le_one (measurable_const.mul (initialClaim_meas ..))
    (unit_meas hm) hn (unit_nn ..) (unit_int a hm)
  have hg : Measurable[information a U.j i] (liftValue a Z) :=
    measurable_const.mul (initial_known hs.ha U d μ B K i)
  rw [initial_at_stop hs i] at he
  rw [condExp_of_stronglyMeasurable (information_le a U.j i) hg.stronglyMeasurable
    (lift_integrable ((initialClaim_int hs i).const_mul (lowRate H)))] at hf
  filter_upwards [he,hf] with o ho ho'
  exact ⟨ho'.trans_eq (one_mul _),ho⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.paid_conditional
#print axioms StableHeat.Cut.Ranked.single_conditional

