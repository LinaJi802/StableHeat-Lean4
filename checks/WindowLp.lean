import checks.WindowEnergy
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ}
variable {x y h c C : ℝ} {B D : ℝ → ℝ → ℝ} {W U : ℝ × ℝ → ℝ}
  {e z q : ℝ × ℝ} {L : Set (ℝ × ℝ)}

lemma kernelPower_norm (ha : 0 < a) (hm : Measurable W) :
    eLpNorm W (ENNReal.ofReal a) volume = (kernelPower a W) ^ (1/a) := by
  have hp : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal ha.le,kernelPower]
  congr 1
  exact lintegral_congr fun z => by
    rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ha.le]

lemma windowK_lp (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) :
    MemLp (windowK T) (ENNReal.ofReal a) volume := by
  have hp := zero_lt_one.trans ha.1
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp),kernelPower_norm hp (windowK_meas _),window_energy ha hT]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

lemma translatedDifference_lp (h : MemLp W (ENNReal.ofReal a) volume) (e) :
    MemLp (translatedDifference W e) (ENNReal.ofReal a) volume :=
  (h.comp_measurePreserving (measurePreserving_add_right volume e)).sub h

lemma kernelPower_finite (ha : 0 < a) (hm : Measurable W)
    (h : MemLp W (ENNReal.ofReal a) volume) : kernelPower a W < ∞ := by
  have hi := h.eLpNorm_lt_top
  rw [kernelPower_norm ha hm] at hi
  exact lt_top_iff_ne_top.mpr fun he => by
    rw [he,ENNReal.top_rpow_of_pos (by positivity)] at hi
    exact lt_irrefl _ hi

end Details

end Manuscript

#print axioms Manuscript.Details.kernelPower_norm
#print axioms Manuscript.Details.windowK_lp
#print axioms Manuscript.Details.translatedDifference_lp
#print axioms Manuscript.Details.kernelPower_finite

