import checks.CompactIntervalMass

noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 

lemma indicator_window (hR : 0 ≤ R) (y : ℝ) :
    exp (-4*R) * (central R).indicator (fun _ => (1:ℝ)) y ≤ window 2 1 0 y := by
  by_cases hy : y ∈ central R
  · rw [indicator_of_mem hy,mul_one,window,sub_zero,sqrt_one,div_one,exp_le_exp]
    linarith only [(central_iff hR).mp hy]
  rw [indicator_of_notMem hy,mul_zero]
  exact (window_pos ..).le

lemma compact_window (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (hz : mass μ-mass η = z)
    (hR : 0 ≤ R) (hm : second μ η z R) :
    exp (-4*R) * (z/2) ≤ difference μ η (window 2 1 0) := by
  have hw := window_data (by norm_num : (0:ℝ) ≤ 2) 1 0
  have he := mul_le_mul_of_nonneg_left (half_mass ho hz hm) (exp_pos (-4*R)).le
  rw [difference_integral ho hw.toBB]
  rw [← integral_const_mul] at he
  exact he.trans (integral_mono (((integrable_const _).indicator measurableSet_Icc).const_mul _)
    hw.integrable (indicator_window hR))

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.indicator_window
#print axioms StableHeat.Growth.Laplace.compact_window

