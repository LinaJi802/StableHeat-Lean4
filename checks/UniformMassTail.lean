import checks.MassPeak
import checks.RegularPower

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

lemma power_half (a : ℝ) (hv : 0 < v) :
    4^a * (v/2)^(-a) = 8^a * v^(-a) := by
  rw [show (8:ℝ) = 4*2 by norm_num,mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by norm_num),
    div_rpow hv.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  ring

variable [IsProbabilityMeasure P]

theorem uniform_mass_tail (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T) (hv : 2 * mass μ < v) :
    P.real {w | v < maxMass (R.path d μ) T w} ≤
      8^a * T * mass μ * v^(-a) := by
  have h := R.regular ha hd μ
  have hp : inputPower P a T (cutRoot a (R.field d μ)) =
      ENNReal.ofReal (mass μ) * ENNReal.ofReal T :=
    (cutRoot_power (zero_lt_one.trans ha.1) T h.nonneg).trans (field_power R ha hd μ T)
  have hi := lt_of_eq_of_lt hp
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hv' : 0 < v := lt_of_le_of_lt (mul_nonneg (by norm_num) (mass_nn _)) hv
  refine (mass_to_peak h.cadlag hT hv).trans
    (((regular_mass_integral h T).tail ha hT (cutRoot_pred a h.predictable) hi
      (cutJump_known a d h.predictable) (cutJump_control a T P _ hd.le)
      (half_pos hv')).trans ((min_le_right _ _).trans ?_))
  rw [hp,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mass_nn _),ENNReal.toReal_ofReal hT,
    power_half a hv']
  exact le_of_eq (by ring)

end Details

end Manuscript

#print axioms Manuscript.Details.power_half
#print axioms Manuscript.Details.uniform_mass_tail

