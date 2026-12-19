import checks.RestoreIntensity

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A E : ℝ → ℝ}

theorem error_via_covariance (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1)
    (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    let V := infiniteTest a r x
    let m := PiD D V f g A
    let W := potential a r x
    Integrable (ratioJump a b D V f g A) (marks a) ∧
    PiD D V f g (fun y => W y*A y) - m*PiD D V f g W +
      r * (∫ q, ratioJump a b D V f g A q ∂marks a) ≤
      ratioConstant a * (1 + J a D r V f g)*m := by
  have hv := infinite_data ha hr x
  have hn := ratio_nn S hv hD hAn
  have hp := (ratio_integral S ha hb hv hD hA hAn hVA hr.le).1
  have h₁ := (covariance_identity S ha hr hD hA hAn hVA).2
  have h₂ := covariance_pair S ha hr hD hA hAn hVA
  have h₃ := restore_integral S ha hb hr hD hA hAn hVA
  have h₄ := mul_le_mul_of_nonneg_right (star_control S ha hr he hD hu) hn
  dsimp only at h₂ h₃
  rw [h₁,dI,integral_smul_measure,ENNReal.toReal_ofReal hr.le,smul_eq_mul] at h₃
  unfold covPi at h₂ h₃
  refine ⟨hp,?_⟩
  linarith only [h₂,h₃,h₄]

theorem gpi_by_covariance (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1)
    (hc : 0 ≤ C) :
    let φ := spatial a C
    let V := infiniteTest a r x
    Integrable (ratioJump a b D V f g (centered r x φ)) (marks a) ∧
      piDrift a b D r x f g φ ≤ ratio a D r x f g (genF a φ) +
        ratioConstant a * (1+J a D r V f g)*ratio a D r x f g φ := by
  have hφ := spatial_smooth ha C
  have hm : BB (move a (carrier a (spatial a C))) := by
    rw [carrier_spatial ha]
    exact bell_move_bb _ _
  have h₁ := carrier_heat S ha hr hφ (carrier_data ha hc) hm x D
  have h₂ := base_heat ha D r x f g
  have hA : Measurable (centered r x (spatial a C)) :=
    hφ.continuous.measurable.comp (show Measurable (coord r x) by unfold coord; fun_prop)
  obtain ⟨hi,h₃⟩ := error_via_covariance S ha hb hr he hD hu hA
    (fun _ => spatial_nn ha hc _) (spatial_data ha hc hr x)
  refine ⟨hi,?_⟩
  rw [piDrift,h₁,h₂]
  change (_ + _ - PiD D _ _ _ (centered r x (spatial a C)) * _ + _) ≤
    _ + _ * PiD D _ _ _ (centered r x (spatial a C))
  linarith only [h₃]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.error_via_covariance
#print axioms StableHeat.Growth.Sampling.gpi_by_covariance

