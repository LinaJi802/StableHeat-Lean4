import checks.RatesAtSecond
import checks.ConditionalNecessaryEvent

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

theorem late_at_rank (i k l : ℕ) :
    ∀ᵐ o ∂law a, forget (sample a) o ∈ lateEvent U a d μ B K H i k l →
      let t := readPair a U.j i k (massNow U a d μ) (forget (sample a) o)
      let s := (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) |
        information a U.j k] o
      (H.level l ≤ t → s ≤ highRate H * liftValue a (initialClaim U a d μ B K k) o) ∧
        (t < H.level l → s ≤ 0) := by
  let X := valued a U.j i k (inClass U a d μ B K l) (massNow U a d μ)
  let E := {o | H.level l ≤ X o}
  have hE : MeasurableSet[information a U.j k] (forget (sample a) ⁻¹' E) :=
    measurableSet_le measurable_const (read_held hs.ha (class_early U a d μ B K l)
      (massNow_read U a d μ) U.j i k)
  have hc := conditional_required (joined_meas a d μ B K H i k hs.hj)
    (successAt_meas a d μ B K H k hs.hj) (late_known hs.ha U d μ B K H i k l) hE
    ((late_level hs i k l).mono fun _ hv hd hj => ⟨hv hd hj,hj.2⟩)
  filter_upwards [hc,single_conditional hs k] with o ho hv he
  have hh := ho he
  have hx : X (forget (sample a) o) =
      readPair a U.j i k (massNow U a d μ) (forget (sample a) o) :=
    indicator_of_mem (show forget (sample a) o ∈ positions a U.j i k
      (inClass U a d μ B K l) from he.1) _
  constructor
  · intro h
    have he' : o ∈ forget (sample a) ⁻¹' E :=
      show H.level l ≤ X (forget (sample a) o) from h.trans_eq hx.symm
    rw [indicator_of_mem he'] at hh
    exact hh.trans hv.2
  · intro h
    have he' : o ∉ forget (sample a) ⁻¹' E :=
      show ¬ H.level l ≤ X (forget (sample a) o) from not_le.mpr (hx.trans_lt h)
    rw [indicator_of_notMem he'] at hh
    exact hh

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.late_at_rank

