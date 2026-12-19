import checks.PaddedSums

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Squares
open StableHeat
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℝ} {J k n j : ℕ} {C R δ η : ℝ} {X Y : Ω → ℝ}

abbrev Indices (k : ℕ) := ↥(Icc (k^2) ((k+1)^2))

instance (k : ℕ) : Nonempty (Indices k) :=
  ⟨⟨k^2,le_rfl,Nat.pow_le_pow_left (by omega) 2⟩⟩

def peak (D : ℕ → Ω → ℝ) (k : ℕ) (w : Ω) :=
  ⨆ n : Indices k, |sumThrough D n w|

omit [MeasurableSpace Ω] in
lemma le_peak (D : ℕ → Ω → ℝ) (hn : n ∈ Icc (k^2) ((k+1)^2)) (w) :
    |sumThrough D n w| ≤ peak D k w :=
  le_ciSup (f := fun m : Indices k => |sumThrough D m w|)
    (finite_range _).bddAbove ⟨n,hn⟩

omit [MeasurableSpace Ω] in
lemma peak_nonneg (D : ℕ → Ω → ℝ) (k : ℕ) (w) : 0 ≤ peak D k w :=
  (abs_nonneg _).trans (le_peak (k := k) (n := k^2) D
    ⟨le_rfl,Nat.pow_le_pow_left (Nat.le_succ _) 2⟩ w)

omit [MeasurableSpace Ω] in
lemma peak_le (D : ℕ → Ω → ℝ) (k : ℕ) (w) :
    peak D k w ≤ |sumThrough D (k^2) w| +
      ∑ j ∈ Finset.Ico (k^2) ((k+1)^2), |D (j+1) w| := by
  refine ciSup_le fun n => ?_
  rw [sumThrough,← Finset.sum_range_add_sum_Ico (fun i => D (i+1) w) n.2.1]
  refine (abs_add_le ..).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs ..).trans ?_))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico le_rfl n.2.2) (fun _ _ _ => abs_nonneg _)

lemma peak_meas (hs : ∀ n, normBound P (sumThrough D n) (C*√n)) (k) :
    AEStronglyMeasurable (peak D k) P :=
  (AEMeasurable.iSup (f := fun n : Indices k => fun w => |sumThrough D n w|)
    fun n => (absolute_member (hs n).1).aestronglyMeasurable.aemeasurable).aestronglyMeasurable

end Squares

end Manuscript

#print axioms Manuscript.Squares.le_peak
#print axioms Manuscript.Squares.peak_le
#print axioms Manuscript.Squares.peak_meas

