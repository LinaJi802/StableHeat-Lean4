import checks.ConditionalPercentiles

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}
open Manuscript.Marks (rank rank_meas rank_borel)

/-- Addition of half a period on [0,1). -/
def halfPeriod (w : ℝ) := if w < 1/2 then w + 1/2 else w - 1/2

lemma halfPeriod_meas : Measurable halfPeriod :=
  Measurable.ite measurableSet_Iio (measurable_id'.add_const _) (measurable_id'.sub_const _)

lemma halfPeriod_preserves : MeasurePreserving halfPeriod uniform uniform := by
  let A := Ico (0:ℝ) (1/2)
  let D := Ico (1/2:ℝ) 1
  have he : uniform = volume.restrict A + volume.restrict D := by
    have hh : Disjoint A D := Ico_disjoint_Ico.mpr
      ((min_le_left _ _).trans (le_max_right _ _))
    rw [← Measure.restrict_union hh measurableSet_Ico,
      show A ∪ D = Ico (0:ℝ) 1 from Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
    refine Measure.restrict_congr_set ?_
    have hz : ∀ᵐ z : ℝ, z ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hz] with z h
    exact and_congr (lt_iff_le_and_ne.trans (and_iff_left h.symm)) Iff.rfl
  have h₁ : (volume.restrict A).map halfPeriod = volume.restrict D := by
    have h := ((measurePreserving_add_right volume (1/2 : ℝ)).restrict_preimage
      (show MeasurableSet D from measurableSet_Ico)).map_eq
    have hh : (fun x : ℝ => x + 1/2) ⁻¹' D = A := by
      ext y
      simp only [A,D,mem_preimage,mem_Ico]
      constructor <;> intro hy <;> constructor <;> linarith [hy.1,hy.2]
    rw [hh] at h
    apply Eq.trans _ h
    exact Measure.map_congr ((ae_restrict_mem (show MeasurableSet A from measurableSet_Ico)).mono
      fun y hy => ite_eq_left hy.2)
  have h₂ : (volume.restrict D).map halfPeriod = volume.restrict A := by
    have h := ((measurePreserving_sub_right volume (1/2 : ℝ)).restrict_preimage
      (show MeasurableSet A from measurableSet_Ico)).map_eq
    have hh : (fun x : ℝ => x - 1/2) ⁻¹' A = D := by
      ext y
      simp only [A,D,mem_preimage,mem_Ico]
      constructor <;> intro hy <;> constructor <;> linarith [hy.1,hy.2]
    rw [hh] at h
    apply Eq.trans _ h
    exact Measure.map_congr ((ae_restrict_mem (show MeasurableSet D from measurableSet_Ico)).mono
      fun y hy => ite_eq_right (not_lt.mpr hy.1))
  refine ⟨halfPeriod_meas,?_⟩
  rw [he,Measure.map_add _ _ halfPeriod_meas,h₁,h₂,add_comm]

lemma flip_quantile (ha : 0 < a) (j : ℕ) (z : ℝ) :
    flip a j z = Manuscript.Marks.quantile a j (halfPeriod (rank a j z)) := by
  have hh : rank a j z < 1/2 ↔ mid a < chart a (radius a j) z :=
    Manuscript.Marks.half_test ha j z
  unfold halfPeriod flip
  by_cases h : rank a j z < 1/2
  · rw [ite_eq_left h,ite_eq_right (not_le.mpr (hh.mp h)),← Manuscript.Marks.hi_eq ha,
      Manuscript.Marks.hi,Manuscript.Marks.firstHalf,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_left (le_of_not_gt (mt hh.mpr h)),← Manuscript.Marks.lo_eq ha,
    Manuscript.Marks.lo,Manuscript.Marks.firstHalf,ite_eq_right h]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.halfPeriod_meas
#print axioms StableHeat.Selection.Randomized.halfPeriod_preserves
#print axioms StableHeat.Selection.Randomized.flip_quantile

