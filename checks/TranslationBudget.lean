import checks.MeanOccupation
import checks.ShiftMeasurable
import checks.InputTransfer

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

variable [IsProbabilityMeasure P]

def shiftCost (a T : ℝ) (L : Set (ℝ × ℝ)) (E : ℝ) (e : ℝ × ℝ) :=
  noiseConstant a * (volume.real L)^(1-1/a) * E^(1/a) *
    kernelNorm a (translatedDifference (windowK T) e)

lemma translation_budget (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T)
    (hl : volume L < ∞)
    (ht : ∀ᵐ z ∂volume.restrict L, z.1 ≤ T ∧ (z+e).1 ≤ T) :
    Budget ((volume.restrict L).prod P) (noiseError μ (R.field d μ) e)
      (shiftCost a T L (flowPower P T (R.field d μ)).toReal e) := by
  have : IsFiniteMeasure (volume.restrict L) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hp := zero_lt_one.trans ha.1
  have h := R.regular ha hd μ
  have hm := translatedDifference_meas (windowK_meas T) e
  have hw := translatedDifference_lp (windowK_lp ha hT) e
  have hi : flowPower P T (R.field d μ) < ∞ := by
    rw [Manuscript.Details.power_after_stopping R ha hd]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  obtain ⟨hf,hb⟩ := input_restricted a T hp h.predictable h.nonneg hm hw hi L
  have hu := (holder_finite ha.1 hb).scale (noiseConstant_pos ha.1).le
  refine (Budget.prod (noiseError_meas μ h.predictable e) (ae_of_all _ fun _ => abs_nonneg _)
    hu ?_).bigger (le_of_eq ?_)
  · filter_upwards [hf,ht] with z hz hzt
    exact cut_weak ha hd.le hT h.predictable (fromKernel_meas hm z) hz
      (shift_convolution R ha hd μ hzt.1 hzt.2)
  rw [shiftCost,kernelNorm_eq hp hm,measureReal_def,Measure.restrict_apply_univ,
    mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  unfold Measure.real
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.translation_budget

