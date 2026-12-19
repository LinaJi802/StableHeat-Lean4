import checks.TruncatedHeat
import StableHeat.Low.Power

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

open Jump
def kernelPower (a : ℝ) (W : ℝ × ℝ → ℝ) :=
  ∫⁻ z, ENNReal.ofReal (|W z| ^ a) ∂volume

lemma window_energy_slices (ha : 0 < a) (T t) :
    (∫⁻ x, ENNReal.ofReal (|windowK T (t,x)| ^ a) ∂volume) =
      (Ioc (0:ℝ) T).indicator (fun t => ENNReal.ofReal (powerConstant a * heatPow a t)) t := by
  by_cases ht : t ∈ Ioc (0:ℝ) T
  · obtain ⟨hi,he⟩ := heat_power_mass ha ht.1 0
    rw [indicator_of_mem ht,← he,ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => rpow_nonneg (heatTest_data ht.1 x |>.nn 0) _)]
    refine lintegral_congr fun x => ?_
    rw [abs_of_nonneg (windowK_nn _ _)]
    simp [windowK,ht]
  simp only [indicator_of_notMem ht,windowK,ite_eq_right ht,abs_zero,
    Real.zero_rpow ha.ne',ENNReal.ofReal_zero,lintegral_zero]

theorem window_energy (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) :
    kernelPower a (windowK T) =
      ENNReal.ofReal (powerConstant a * (T ^ drain a / drain a)) := by
  have hp := zero_lt_one.trans ha.1
  have hm : Measurable (fun z => ENNReal.ofReal (|windowK T z| ^ a)) := ((continuous_abs.measurable.comp (windowK_meas T)).pow_const a).ennreal_ofReal
  rw [kernelPower,Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable]
  simp_rw [window_energy_slices hp T]
  rw [lintegral_indicator measurableSet_Ioc,← heatPow_total ha hT,
    ← integral_const_mul,ofReal_integral_eq_lintegral_ofReal ((heatPow_int ha hT).const_mul _) ?_]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg (powerConstant_pos hp).le
    (heatPow_pos a ht.1).le

end Details

end Manuscript

#print axioms Manuscript.Details.window_energy_slices
#print axioms Manuscript.Details.window_energy

