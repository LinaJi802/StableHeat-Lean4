import checks.PointHeatSlice

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma unit_remainder_budget (hT : T ∈ Icc (0:ℝ) 1) :
    Budget (strip T) unitRemainder (T * (3*T^2)) := by
  have hb : Budget (spanTime T) (fun _ => 3*T^2) (T * (3*T^2)) := by
    refine ⟨ae_of_all _ fun _ => show (0:ℝ) ≤ 3*T^2 by positivity,
      (integrableOn_const measure_Ioc_lt_top.ne),?_⟩
    rw [spanTime,setIntegral_const,Real.volume_real_Ioc_of_le hT.1,sub_zero,smul_eq_mul]
  refine Budget.prod unit_rem_meas ?_ hb ?_
  · change 0 ≤ᵐ[strip T] unitRemainder
    rw [← band_measure]
    exact (ae_restrict_mem (band_meas T)).mono fun _ h => unit_rem_nn (band_mem.mp h).1 _
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => unit_slice ht hT.2

theorem point_heat_tail (hT : T ∈ Icc (0:ℝ) 1) :
    tail (box 1) (heatBox T pointInitial) ≤ T * (3*T^2) := by
  have hb := (unit_remainder_budget hT).le
  rw [← band_measure,← integral_indicator (band_meas _),unitRemainder,indicator_indicator,
    inter_comm] at hb
  rw [tail,← integral_indicator (box_meas _).compl,heatBox,indicator_indicator]
  exact hb

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.unit_remainder_budget
#print axioms Manuscript.Mesh.point_heat_tail

