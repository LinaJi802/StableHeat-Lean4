import checks.AllRealAges
import checks.SingleRankConditional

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


def lateEvent (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i k l : ℕ) :=
  pairEvent U a d μ B K i k l \ shortEvent U a d μ B K H i k l

lemma late_known (ha : a ∈ Ioo (1:ℝ) 2) (U d μ B K H i k l) :
    MeasurableSet[information a U.j k]
      (forget (sample a) ⁻¹' lateEvent U a d μ B K H i k l) :=
  (class_known ha U d μ B K i k l).diff (short_known ha U d μ B K H i k l)

lemma age_of_late (he : o ∈ lateEvent U a d μ B K H i k l) :
    H.pause l ≤ (slot a U.j k o).1 - (slot a U.j i o).1 := by
  by_contra! h
  exact he.2 ⟨he.1.1,he.1.2.1,he.1.2.2.1,h,he.1.2.2.2⟩

lemma initial_at_second (hp : o ∈ pairEvent U a d μ B K i k l) :
    initialClaim U a d μ B K k o = U.massAt a d μ o.1 (slot a U.j k o) :=
  indicator_of_mem (show o ∈ singleAccepted U a d μ B K k from
    ⟨hp.2.1,hp.2.2.2.2.2⟩) _

variable (hs : Setup a d μ B K H U)
include hs

theorem late_level (i k l : ℕ) :
    ∀ᵐ o ∂sample a, o ∈ lateEvent U a d μ B K H i k l →
      o ∈ joined U a d μ B K H i k →
        H.level l ≤ valued a U.j i k (inClass U a d μ B K l) (massNow U a d μ) o := by
  filter_upwards [actual_at_ranks hs.ha hs.hd.1 U μ B K H] with o ho he hj
  let t := (slot a U.j k o).1 - (slot a U.j i o).1
  have hh : H.pause l ≤ horizon U.j := by linarith only [(H.duration l).2,horizon_long hs.hj]
  have ht : H.pause l ≤ min t (horizon U.j) := le_min (age_of_late he) hh
  have hm : min t (horizon U.j) ∈ Icc 0 (horizon U.j) :=
    ⟨(H.duration l).1.le.trans ht,min_le_right ..⟩
  have hit := he.1
  unfold pairEvent at hit
  rw [valued,indicator_of_mem hit]
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow (H.duration l).1.le
    (ht.trans (le_add_of_nonneg_left (grid_pos U.j).le)) H.hβ.le) H.hz.le).trans
      (((ho i).mp hj.1).2.1 _ hm)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.late_known
#print axioms StableHeat.Cut.Ranked.age_of_late
#print axioms StableHeat.Cut.Ranked.initial_at_second
#print axioms StableHeat.Cut.Ranked.late_level

