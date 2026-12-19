import checks.FullArrivalEstimates
import checks.SecondMomentByRank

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


def literalCount (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (o : Outcome) : ℝ :=
  ∑' i : ℕ, unitEvent (literalSuccess U a d μ B K H i) o

lemma real_flag (p : Prop) : flag p ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (flag_le p)

lemma literal_count_eq (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (U μ B K H) :
    literalCount U a d μ B K H =ᵐ[sample a] fun o => (countS U a d μ B K H o).toReal := by
  filter_upwards [actual_at_ranks ha hd U μ B K H,good_list ha U.j] with o ho hv
  obtain ⟨S,h⟩ := hv
  have he : countS U a d μ B K H o = ∑' i, flag (rankHit U a d μ B K H i o) :=
    rank_sum h d μ B K H o.2
  rw [literalCount,he,ENNReal.tsum_toReal_eq (fun i => real_flag (rankHit U a d μ B K H i o))]
  refine tsum_congr fun i => ?_
  have hx : rankHit U a d μ B K H i o ↔ o ∈ literalSuccess U a d μ B K H i := ho i
  unfold unitEvent
  by_cases hi : rankHit U a d μ B K H i o
  · rw [indicator_of_mem (hx.mp hi),yes hi,ENNReal.toReal_one]
  rw [indicator_of_notMem (mt hx.mpr hi),no hi,ENNReal.toReal_zero]

theorem literal_integrable (hs : Setup a d μ B K H U) :
    Integrable (literalCount U a d μ B K H) (sample a) ∧
    Integrable (fun o => literalCount U a d μ B K H o ^ 2) (sample a) := by
  have he := literal_count_eq hs.ha hs.hd.1 U μ B K H
  exact ⟨(rank_integrals hs).1.congr he.symm,
    (rank_integrals hs).2.1.congr (he.symm.mono fun _ h => congrArg (· ^ (2:ℕ)) h)⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.real_flag
#print axioms StableHeat.Cut.Ranked.literal_count_eq
#print axioms StableHeat.Cut.Ranked.literal_integrable

