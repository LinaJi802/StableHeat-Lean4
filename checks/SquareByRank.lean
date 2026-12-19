import checks.RankedDistancePartition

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

def orderedCount (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (o : Outcome) :=
  ∑' i, ∑' l, ∑' k, flag (o ∈ jointClass U a d μ B K H i k l)

lemma ordered_meas (a d μ B K H) (hj : 1 ≤ U.j) : Measurable (orderedCount U a d μ B K H) :=
  Measurable.tsum fun _ => Measurable.tsum fun _ => Measurable.tsum fun _ =>
    mflag (joint_meas _ _ _ _ _ _ _ _ _ hj)

lemma oriented_total (U a d μ B K H o) :
    (∑' i, ∑' k, oriented U a d μ B K H i k o) = orderedCount U a d μ B K H o := by
  unfold orderedCount
  exact tsum_congr fun i => (tsum_congr fun k => class_partition U a d μ B K H i k o).trans
    tsum_comm

theorem square_decompose (h : Candidates a U.j o.1 S) (d μ B K H) :
    countS U a d μ B K H o ^ 2 = countS U a d μ B K H o +
      2 * orderedCount U a d μ B K H o := by
  let f := fun i => flag (rankHit U a d μ B K H i o)
  let J := fun i k => oriented U a d μ B K H i k o
  have hx : countS U a d μ B K H o = ∑' i, f i := rank_sum h d μ B K H o.2
  have he (i) : (∑' k, f i * f k) = f i + ((∑' k, J i k) + ∑' k, J k i) := by
    rw [← tsum_add (f := fun k => J i k) (g := fun k => J k i)]
    refine (tsum_congr (fun k => rank_product h d μ B K H i k)).trans ?_
    rw [tsum_add,tsum_ite_eq']
  rw [hx,sq,← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left (a := f _)]
  rw [tsum_congr he,tsum_add,tsum_add,
    tsum_comm (f := fun i k => J k i),two_mul]
  have hf : (∑' i, ∑' k, J i k) = orderedCount U a d μ B K H o := oriented_total ..
  rw [hf]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.ordered_meas
#print axioms StableHeat.Cut.Ranked.oriented_total
#print axioms StableHeat.Cut.Ranked.square_decompose

