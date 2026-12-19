import checks.MeanOccupation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint Cloud
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} [IsProbabilityMeasure P]

open Heat
variable {D : Set ℝ} {f : ℝ → ℝ} {e : ℝ × ℝ}


def endStrip (T h : ℝ) := {r ∈ Ioc (0:ℝ) T | r+h ∉ Ioc (0:ℝ) T}

lemma endStrip_meas (T h) : MeasurableSet (endStrip T h) :=
  measurableSet_Ioc.inter (((measurable_id'.add_const h) measurableSet_Ioc).compl)

lemma endStrip_width (T h) : volume (endStrip T h) ≤ ENNReal.ofReal |h| := by
  rcases le_total 0 h with hh|hh
  · have he : endStrip T h ⊆ Ioc (T-h) T := by
      rintro r ⟨⟨hr,ht⟩,hn⟩
      refine ⟨?_,ht⟩
      by_contra! hb
      exact hn ⟨by linarith,by linarith⟩
    refine (measure_mono he).trans_eq ?_
    rw [Real.volume_Ioc,sub_sub_cancel,abs_of_nonneg hh]
  · have he : endStrip T h ⊆ Ioc 0 (-h) := by
      rintro r ⟨⟨hr,ht⟩,hn⟩
      refine ⟨hr,?_⟩
      by_contra! hb
      exact hn ⟨by linarith,by linarith⟩
    refine (measure_mono he).trans_eq ?_
    rw [Real.volume_Ioc,sub_zero,abs_of_nonpos hh]

lemma one_strip (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T h) :
    occupation P (R.field d μ) (endStrip T h) univ ≤ ENNReal.ofReal (|h| * mass μ) := by
  rw [strip_mass R ha hd μ (endStrip_meas T h) (fun _ hh => hh.1.1),
    ENNReal.ofReal_mul (abs_nonneg _),mul_comm]
  gcongr
  exact endStrip_width T h

theorem end_strips (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T) (e : ℝ × ℝ) :
    occupation P (R.field d μ) (endStrip T e.1) univ +
      occupation P (R.field d μ) (endStrip T (-e.1)) univ ≤
      ENNReal.ofReal (2 * ‖e‖ * mass μ) := by
  refine (add_le_add (one_strip R ha hd μ T _) (one_strip R ha hd μ T _)).trans ?_
  rw [abs_neg,← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (mass_nn _))
    (mul_nonneg (abs_nonneg _) (mass_nn _)),← add_mul,← two_mul]
  apply ENNReal.ofReal_le_ofReal
  have he : |e.1| ≤ ‖e‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le e
  exact mul_le_mul_of_nonneg_right (by gcongr) (mass_nn _)

end Details

end Manuscript

#print axioms Manuscript.Details.endStrip_meas
#print axioms Manuscript.Details.endStrip_width
#print axioms Manuscript.Details.one_strip
#print axioms Manuscript.Details.end_strips

