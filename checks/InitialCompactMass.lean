import checks.GapBounds
import checks.NormalizedMoment

noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 

open Manuscript.Ordered (normalized moment_bound)
theorem normalized_half (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ))
    (he : mass μ - mass η = z) (hz : 0 < z) (hR : 0 < R)
    (hm : (∫⁻ y, ENNReal.ofReal (y^2) ∂normalized μ η z) ≤ ENNReal.ofReal R) :
    1/2 ≤ (normalized μ η z).real (Icc (-√(2*R)) √(2*R)) := by
  obtain ⟨hi,ht⟩ := moment_bound hz hR hm
  have hh := half_mass ho he (R := R) ⟨hi,(div_le_iff₀ hz).mp ht⟩
  rw [integral_indicator (show MeasurableSet (central R) from measurableSet_Icc),setIntegral_const,
    smul_eq_mul,mul_one] at hh
  rw [measureReal_def,normalized,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),one_div z,inv_mul_eq_div,le_div_iff₀ hz]
  exact le_trans (by apply le_of_eq;ring : (1:ℝ)/2*z ≤ z/2) hh

lemma cone_on_center (ha : a ∈ Ioo (1:ℝ) 2) (hd : Roof a D) (hR : 0 ≤ R)
    (ht : T ∈ Icc (1/2:ℝ) (5/4)) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-√(2*R)) √(2*R)) :
    0 < lo a * exp (-4*R) ∧ lo a * exp (-4*R) ≤ cone a T x 0 y := by
  have hh := indicator_window hR y
  rw [indicator_of_mem (show y ∈ central R from hy),mul_one] at hh
  exact ⟨mul_pos (lo_pos ha) (exp_pos _),
    (mul_le_mul_of_nonneg_left hh (lo_pos ha).le).trans (tube ha hd ht hx y).1⟩

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.normalized_half
#print axioms StableHeat.Growth.Laplace.cone_on_center

