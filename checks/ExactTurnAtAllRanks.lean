import checks.InvolutionAtRanks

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


theorem literal_stable (ha : a ∈ Ioo (1:ℝ) 2) (U : Rule) (d μ B K H) :
    ∀ᵐ o ∂sample a, ∀ i,
      (actualSuccess U a d μ B K H i (Randomized.T a U.j i o) ↔
        actualSuccess U a d μ B K H i o) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [unchanged_at_rank ha U d μ B K i] with o ho
  obtain ⟨_,he,_,hx,hc,_⟩ := ho
  refine and_congr he ?_
  change all_times H U.j (slot a U.j i (Randomized.T a U.j i o)).2.1
    (compared a d μ U.j i (Randomized.T a U.j i o)) ↔
    all_times H U.j (slot a U.j i o).2.1 (compared a d μ U.j i o)
  rw [hx,hc]

theorem stable_by_real_ages (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (U : Rule) (μ B K H i) :
    ∀ᵐ o ∂sample a, rankHit U a d μ B K H i (Randomized.T a U.j i o) ↔
      rankHit U a d μ B K H i o := by
  have ht := actual_at_ranks ha hd U μ B K H
  filter_upwards [ht,literal_stable ha U d μ B K H,
    (T_by_conditioning ha U.j i).quasiMeasurePreserving.ae ht] with o he hh hv
  exact (hv i).trans ((hh i).trans (he i).symm)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.literal_stable
#print axioms StableHeat.Cut.Ranked.stable_by_real_ages

