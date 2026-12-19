import checks.ConditionalInsertion

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}
open Manuscript.Marks (rank rank_meas rank_borel)

/-- One coordinate can be integrated out against any nonnegative functional
which is insensitive to its size within the candidate band. -/
theorem single_percentile (ha : a ∈ Ioo (1:ℝ) 2) (hB : MeasurableSet B)
    (hm : Measurable F) (h : Ignores a j i F) :
    (∫⁻ ω in {ω | occurs a j i ω}, flag (percentile a j i ω ∈ B) * F ω ∂base a) =
      uniform B * ∫⁻ ω in {ω | occurs a j i ω}, F ω ∂base a := by
  have hg := mark_factor ha hB (insertedMean_meas a j i hm)
    (fun hs => insertedMean_same h hs)
  have hk := pick_integral ha j i (X := fun ω _ => F ω) (hm.comp measurable_fst)
  have h₁ := pick_integral ha j i
    (X := fun ω p => flag (rank a j p.2.2 ∈ B) * F ω)
    ((mflag (((rank_meas a j).comp measurable_snd.snd.snd) hB)).mul (hm.comp measurable_fst))
  refine h₁.trans (Eq.trans ?_ (hg.trans (congrArg (uniform B * ·) (Eq.trans ?_ hk.symm))))
  · refine lintegral_congr fun p => ?_
    rw [insertedMean,← lintegral_const_mul' _ _ (flag_fin _),
      ← lintegral_const_mul' _ _ (flag_fin _)]
    refine lintegral_congr fun ω => ?_
    rw [atRank,flag_and]
    ac_rfl
  refine lintegral_congr fun p => ?_
  rw [insertedMean,← lintegral_const_mul' _ _ (flag_fin _)]
  exact lintegral_congr fun ω => by rw [atRank,flag_and,mul_assoc]

lemma percentile_event (ha : a ∈ Ioo (1:ℝ) 2) (hB : MeasurableSet B)
    {A : Set World} (hm : MeasurableSet A) (h : Ignores a j i (fun ω => flag (ω ∈ A))) :
    base a {ω | occurs a j i ω ∧ percentile a j i ω ∈ B ∧ ω ∈ A} =
      uniform B * base a {ω | occurs a j i ω ∧ ω ∈ A} := by
  have hh := single_percentile ha hB (mflag (I := fun ω => ω ∈ A) hm) h
  simp_rw [← flag_and] at hh
  rw [flag_integral _ (I := fun ω => percentile a j i ω ∈ B ∧ ω ∈ A)
    (((percentile_meas a j i) hB).inter hm),flag_integral _ (I := fun ω => ω ∈ A) hm,
    Measure.restrict_apply' (moccurs ..),Measure.restrict_apply' (moccurs ..),
    inter_comm _ {ω | occurs a j i ω},inter_comm _ {ω | occurs a j i ω}] at hh
  exact hh

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.single_percentile
#print axioms StableHeat.Selection.Randomized.percentile_event

