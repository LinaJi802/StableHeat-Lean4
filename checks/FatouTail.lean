import checks.FatouHeatInput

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


def swings (X : SPDE.Path Ω) (μ : SPDE.State) (t : ℝ) (w : Ω) := mass (X t w) - mass μ

theorem peak_by_fatou (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T) (hv : 0 < v) :
    P.real {w | v < peak (swings (R.path d μ) μ) T w} ≤ 4^a * v^(-a) * (mass μ * T) := by
  have h := R.regular ha hd μ
  have hp := power_by_fatou R ha hd μ T
  have hi := lt_of_le_of_lt hp
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine ((regular_mass_integral h T).tail ha hT (cutRoot_pred a h.predictable) hi
    (cutJump_known a d h.predictable) (cutJump_control a T P _ hd.le) hv).trans
    ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine (ENNReal.toReal_mono (by finiteness) hp).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mass_nn _),ENNReal.toReal_ofReal hT]

theorem tail_by_fatou (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T) (hv : 2 * mass μ < v) :
    P.real {w | v < maxMass (R.path d μ) T w} ≤
      8^a * T * mass μ * v^(-a) := by
  have hv' : 0 < v := lt_of_le_of_lt (mul_nonneg (by norm_num) (mass_nn _)) hv
  refine (mass_to_peak (R.regular ha hd μ).cadlag hT hv).trans
    ((peak_by_fatou R ha hd μ hT (half_pos hv')).trans_eq ?_)
  rw [power_half a hv']
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.peak_by_fatou
#print axioms Manuscript.Details.tail_by_fatou

