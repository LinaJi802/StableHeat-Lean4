import checks.RectangleTranslation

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

lemma shiftCost_limit (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) (L E) :
    Tendsto (shiftCost a T L E) (𝓝 0) (𝓝 0) := by
  simpa only [mul_zero] using! (window_translation_limit ha hT).const_mul
    (noiseConstant a * volume.real L ^ (1-1/a) * E ^ (1/a))

theorem uniform_rectangle [IsProbabilityMeasure P] (R : Rain a P ℱ)
    (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State) (hT : 0 ≤ T)
    (hl : MeasurableSet L) (hl' : volume L < ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in 𝓝 (0 : ℝ × ℝ), ∀ d > 0,
      (∫ w, ∫ z in overlapSet L T e,
        |translatedDifference (noisyPart μ (R.field d μ) w) e z| ∂volume ∂P) < ε := by
  filter_upwards [(shiftCost_limit ha hT L (mass μ * T)).eventually (gt_mem_nhds hε)]
    with e he d hd
  have h := rectangle_translation R ha hd μ hT hl hl' e
  rw [← expected_flowPower R ha hd μ T,Manuscript.Details.power_after_stopping R ha hd,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mass_nn _),ENNReal.toReal_ofReal hT] at h
  exact h.trans_lt he

end Details

end Manuscript

#print axioms Manuscript.Details.shiftCost_limit
#print axioms Manuscript.Details.uniform_rectangle

