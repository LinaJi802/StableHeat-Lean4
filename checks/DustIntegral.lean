import checks.ThinDistribution

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
variable {δ z : ℝ}

lemma band_power (ha : 1 < a) (hd : 0 < δ) (hz : 0 < z) :
    (∫ ξ in Ioi δ, ξ^(-a)*bandInd ξ z) = (max δ z)^(1-a)/(a-1) := by
  have he : (fun ξ : ℝ => ξ^(-a)*bandInd ξ z) = (Ici z).indicator (fun ξ => ξ^(-a)) := by
    ext ξ
    by_cases ht : z ≤ ξ <;> simp [bandInd,hz,indicator,ht]
  have hm : 0 < max δ z := hd.trans_le (le_max_left _ _)
  rw [he,Measure.restrict_congr_set Ioi_ae_eq_Ici,setIntegral_indicator measurableSet_Ici,
    Ici_inter_Ici,Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    integral_Ioi_rpow_of_lt (by linarith) hm,show -a+1 = 1-a by ring]
  rw [show 1-a = -(a-1) by ring,neg_div_neg_eq]

theorem dust_integral_value (ha : 1 < a) (hd : 0 < δ) (hz : 0 < z) :
    (a-1)*δ^a*(∫ ξ in Ioi δ, ξ^(-a)*bandInd ξ z) =
      if z ≤ δ then δ else δ^a*z^(1-a) := by
  have ht : 0 < a-1 := by linarith
  rw [band_power ha hd hz,show (a-1)*δ^a*(max δ z ^ (1-a)/(a-1)) =
    δ^a * (max δ z)^(1-a) by field_simp]
  split
  next h => rw [max_eq_left h,← rpow_add hd,add_sub_cancel,rpow_one]
  next h => rw [max_eq_right (le_of_not_ge h)]

theorem dust_integral (ha : 1 < a) (hd : 0 < δ) (hz : 0 ≤ z) :
    dust a δ z ≤ (a-1)*δ^a*(∫ ξ in Ioi δ, ξ^(-a)*bandInd ξ z) := by
  rcases hz.eq_or_lt with h|hp
  · subst z
    simp [dust_zero a hd.le,bandInd]
  rw [dust_integral_value ha hd hp]
  split
  · exact dust_bound ha hd z
  exact min_le_right _ _

end Details

end Manuscript

#print axioms Manuscript.Details.band_power
#print axioms Manuscript.Details.dust_integral_value
#print axioms Manuscript.Details.dust_integral
