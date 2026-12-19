import checks.MarkBudgets
import checks.HighMarkBudget
import StableHeat.Compensation.Full

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T v x y : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {F : Poisson.Field Ω} {H : SPDE.Density Ω}

variable [IsProbabilityMeasure P]

theorem expected_small_squares (N : Poisson.Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hh : Predictable ℱ H) (hi : inputPower P a T H < ∞) (hf : Known ℱ F)
    (hb : Controlled P a T F H) (hv : 0 < v) :
    (∫⁻ w, ∫⁻ p, ENNReal.ofReal (segmentField (lowMark H F v) 0 T w p ^ 2) ∂N.N w ∂P) ≤
      ENNReal.ofReal (4 * v^((2:ℝ)-a) * (inputPower P a T H).toReal) := by
  let hp := predict ℱ
  have hm := ((split_known hh hf v).1.segment 0 T)
  have he := (N.compensation
    (((show Measurable (uncurry _) from hm).pow_const 2).ennreal_ofReal)).2
  clear hp
  exact he.trans_le (lowMark_budget ha hh hi hf hb hv).cap

theorem expected_large_variation (N : Poisson.Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hh : Predictable ℱ H) (hi : inputPower P a T H < ∞) (hf : Known ℱ F)
    (hb : Controlled P a T F H) (hv : 0 < v) :
    (∫⁻ w, ∫⁻ p, ENNReal.ofReal |segmentField (highMark H F v) 0 T w p| ∂N.N w ∂P) +
    (∫⁻ q, ENNReal.ofReal |segmentField (highMark H F v) 0 T q.1 q.2| ∂P.prod (intensity a)) ≤
      ENNReal.ofReal (8 * v^((1:ℝ)-a) * (inputPower P a T H).toReal) := by
  let hp := predict ℱ
  have hm := ((split_known hh hf v).2.segment 0 T)
  have he := (N.compensation (continuous_abs.measurable.comp hm).ennreal_ofReal).2
  clear hp
  have hc := (highMark_budget ha hh hi hf hb hv).cap
  refine (add_le_add (he.trans_le hc) hc).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.expected_small_squares
#print axioms Manuscript.Details.expected_large_variation

