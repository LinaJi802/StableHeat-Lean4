import checks.SpatialExitSlice

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}


open SourceStop


namespace AtExit
open Laplace
variable {τ : Ω → ℝ} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "R₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z

local notation "K₀" => exp (√(ell h)) * z
local notation "σ₁" => clipped (capital X Y) (exp (√(ell h))*z)
local notation "A₁" => reached (capital X Y) (exp (√(ell h))*z)


lemma center_time (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hz : 0 < z)
    (hc : Envelope a C) (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (s : ℝ) :
    (∫⁻ b, slice a z h s μ η b ∂sample) ≤
      (ENNReal.ofReal C * ENNReal.ofReal ((mass μ-mass η)/z)) * rest a h s := by
  have hi := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (ENNReal.ofReal_ne_top (r := (mass μ-mass η)/z))
  rw [sample,lintegral_prod _ (slice_meas ha z h s μ η).aemeasurable,rest,
    ← lintegral_const_mul' _ _ hi,Measure.restrict_congr_set
      (Ioc_ae_eq_Icc : Ioc s 1 =ᵐ[volume] Icc s 1),← lintegral_indicator measurableSet_Icc]
  refine le_trans ?_ (lintegral_mono' (show times ≤ volume from Measure.restrict_le_self) le_rfl)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (1/2:ℝ)) (b := 1))]
    with t ht
  by_cases hs : s ≤ t
  · rw [indicator_of_mem (show t ∈ Icc s 1 from ⟨hs,ht.2⟩)]
    simp only [slice,ite_eq_left hs]
    exact centers ha hh hz hc hs ho
  simp only [slice,ite_eq_right hs,lintegral_zero]
  exact bot_le

omit m in
lemma bill_formula (w : Ω) (b : ℝ × ℝ) :
    bill X Y a z h τ A (b,w) = A.indicator
      (fun w => slice a z h (τ w) (X (τ w) w) (Y (τ w) w) b) w := by
  by_cases he : w ∈ A
  · by_cases ht : τ w ≤ b.1
    · rw [bill,weight,indicator_of_mem (show (b,w) ∈ test τ A from ⟨he,ht⟩),indicator_of_mem he,
        slice,ite_eq_left ht]
      rfl
    have hu : (b,w) ∉ test τ A := fun h => ht h.2
    rw [bill,weight,indicator_of_notMem hu,mul_zero,indicator_of_mem he,slice,ite_eq_right ht]
  have hu : (b,w) ∉ test τ A := fun h => he h.1
  rw [bill,weight,indicator_of_notMem hu,mul_zero,indicator_of_notMem he]

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.center_time
#print axioms StableHeat.Growth.Sampling.AtExit.bill_formula

