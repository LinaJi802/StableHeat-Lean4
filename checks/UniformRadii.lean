import checks.DyadicBoxes

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}

lemma radii (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hB : 0 < B) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop atTop ∧ ∀ n,
      ξ (tailBox R n)ᶜ ≤ ((B * budget n : ℝ≥0) : ℝ≥0∞) * budget n := by
  choose A hA he using fun n => Loeb.tails ξ
    (ε := ((B * budget n : ℝ≥0) : ℝ≥0∞) * budget n)
    (by have := budget_pos n; positivity)
  choose r hr using fun n => (hA n).isBounded.subset_closedBall 0
  let R := fun n : ℕ => (n:ℝ) + ∑ i ∈ Finset.range (n+1), |r i|
  refine ⟨R,strictMono_nat_of_lt_succ ?_,tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (g := R)
    (fun k => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)) tendsto_natCast_atTop_atTop,fun n => ?_⟩
  · intro n
    unfold R
    rw [Finset.sum_range_succ _ (n+1), Nat.cast_succ]
    linarith [abs_nonneg (r (n+1))]
  refine le_trans (measure_mono (compl_subset_compl.mpr ((hr n).trans ?_))) (he n)
  have hl : r n ≤ R n :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (le_add_of_nonneg_left (by positivity)))
  simpa [tailBox,Real.closedBall_eq_Icc] using
    Metric.closedBall_subset_closedBall (x := (0:ℝ)) hl

def screensTails (μ : State) (B : ℝ≥0) (R : ℕ → ℝ) :=
  ∀ n, ((2:ℝ≥0) • Cut.diffuse 2 μ) (tailBox R n)ᶜ ≤
    ((B * budget n : ℝ≥0) : ℝ≥0∞) * budget n

lemma heat_radii (μ : State) (hB : 0 < B) :
    ∃ R, StrictMono R ∧ Tendsto R atTop atTop ∧ screensTails μ B R :=
  radii ((2:ℝ≥0) • Cut.diffuse 2 μ) hB

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.radii
#print axioms StableHeat.Selection.Randomized.heat_radii

