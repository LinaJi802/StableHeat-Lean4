import checks.GeometricProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {τ T : ℝ}

/-- Restore the order E ∫ ds ∫ dx in line 1049, before finiteness is known. -/
theorem positive_order {Z : Site Ω → ℝ≥0∞} (hm : Measurable Z) :
    (∫⁻ w, Z w ∂averageMeasure P τ T) =
      ∫⁻ ω, ∫⁻ s in Ioc τ T, ∫⁻ x, ENNReal.ofReal (exp (-√(1+x^2))) * Z (x,s,ω)
        ∂volume ∂volume ∂P := by
  change (∫⁻ w, Z w ∂SPDE.spatialWeight.prod ((volume.restrict (Ioc τ T)).prod P)) = _
  rw [lintegral_prod_symm _ hm.aemeasurable,
    lintegral_prod_symm _ (hm.lintegral_prod_left' (μ := SPDE.spatialWeight)).aemeasurable]
  refine lintegral_congr fun ω => lintegral_congr fun s => ?_
  exact SPDE.weighted_lintegral (hm.comp (measurable_id'.prodMk measurable_const))

theorem signed_order {Z : Site Ω → ℝ} (hi : Integrable Z (averageMeasure P τ T)) :
    (∫ w, Z w ∂averageMeasure P τ T) =
      ∫ ω, ∫ s in Ioc τ T, ∫ x, exp (-√(1+x^2))*Z (x,s,ω) ∂volume ∂volume ∂P := by
  change Integrable Z (SPDE.spatialWeight.prod ((volume.restrict (Ioc τ T)).prod P)) at hi
  change (∫ w, Z w ∂SPDE.spatialWeight.prod ((volume.restrict (Ioc τ T)).prod P)) = _
  rw [integral_prod_symm _ hi, integral_prod_symm _ hi.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [SPDE.spatialWeight, integral_withDensity_eq_integral_toReal_smul
    SPDE.ψ_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (SPDE.ψ_pos x).le, smul_eq_mul]; rfl)

theorem bracket_endpoints (P : Measure Ω) (τ T : ℝ) :
    averageMeasure P τ T = weightMeasure.prod ((volume.restrict (Icc τ T)).prod P) := by
  unfold averageMeasure
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc : Ioc τ T =ᵐ[volume] Icc τ T)]

end Details

end Manuscript

#print axioms Manuscript.Details.positive_order
#print axioms Manuscript.Details.signed_order
#print axioms Manuscript.Details.bracket_endpoints

