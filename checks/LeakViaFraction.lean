import checks.SurchargeEquivalence

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem relative_drift_chain (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : 0 < b) (hd : 0 < δ) (hr : 0 < r) (ht : 0 ≤ t)
    (hu : ∀ z, enlarged a b δ t z ^ (1/p a) ≤ ceilingRate a C b t)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let V := infiniteTest a r x
    let W := moving a b δ t r x
    let P := PiD D V f g (spatialCharge a b δ t r x f g)
    let H := hValue V W g
    let L := -(8/9)*(∫ q, surcharge a D V W f g q ∂dI a r)
    hDrift a (8/9) D r V W f g / H = L ∧
    L ≥ -(8/9)*P ∧ -(8/9)*P ≥ -lossRate a C b t := by
  obtain ⟨_,h₁,h₂,h₃⟩ := surcharge_chain S ha hb hd hr ht hu he hD
  have hv := infinite_data ha hr x
  have hw : Data (moving a b δ t r x) := zoom_data (enlarged_data ha hb hd t) hr a x
  have hh (y) : infiniteTest a r x y ≤ moving a b δ t r x y :=
    mul_le_mul_of_nonneg_left (enlarged_ge ha hb.le hd ht (coord r x y)) (rpow_pos_of_pos hr _).le
  have hi := (surcharge_bound S ha hv hw hh he hD
    (fun y => (le_div_iff₀' hr).mpr (moving_size ha hb hd hr hu x y))).1
  refine ⟨?_,mul_le_mul_of_nonpos_left (h₁.trans_eq h₂) (by norm_num),?_⟩
  · rw [(hDrift_eq S ha hv hw hi (8/9) r).2,mul_div_cancel_right₀ _
      (show hValue (infiniteTest a r x) (moving a b δ t r x) g ≠ 0 from (exp_pos _).ne'),dI,integral_smul_measure,
      ENNReal.toReal_ofReal hr.le,smul_eq_mul]
    ring
  rw [lossRate,← neg_mul]
  exact mul_le_mul_of_nonpos_left h₃ (by norm_num)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.relative_drift_chain

