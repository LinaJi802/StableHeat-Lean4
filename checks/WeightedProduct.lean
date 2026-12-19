import checks.WeightedDensity

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {I Ω : Type*} [i : MeasurableSpace I] [m : MeasurableSpace Ω]
  {ν : Measure I} {Q : I → Measure Ω} {Λ : Measure (I × Ω)} {w : I → ℝ≥0∞}
  {F : I × Ω → ℝ≥0∞} {A : Set (I × Ω)} {Y : I × Ω → ℝ}

theorem WeightedLaw.product {P : Measure Ω} [SFinite P] {G : I → Ω → ℝ≥0∞}
    (hf : AEMeasurable F (ν.prod P)) (hg : ∀ᵐ x ∂ν, AEMeasurable (G x) P)
    (hw : ∀ᵐ x ∂ν, w x ≠ 0) (hu : ∀ᵐ x ∂ν, w x ≠ ∞)
    (he : ∀ᵐ x ∂ν, ∀ y, F (x,y) = w x * G x y) :
    WeightedLaw ((ν.prod P).withDensity F) ν w (fun x => P.withDensity (G x)) := by
  have eq (g : I × Ω → ℝ≥0∞) (hm : Measurable g) :
      (fun x => ∫⁻ y, (F*g) (x,y) ∂P) =ᵐ[ν]
      (fun x => w x * ∫⁻ y, g (x,y) ∂P.withDensity (G x)) := by
    filter_upwards [hg,hu,he] with x hx hu' h
    have hm' : Measurable (fun y => g (x,y)) := hm.comp (measurable_const.prodMk measurable_id')
    rw [lintegral_withDensity_eq_lintegral_mul₀ hx hm'.aemeasurable,← lintegral_const_mul' _ _ hu']
    apply lintegral_congr
    intro y
    rw [Pi.mul_apply,h,mul_assoc]
    rfl
  refine ⟨hw,hu,fun g hm => ?_,fun g hm => ?_⟩
  · exact (hf.mul hm.aemeasurable).lintegral_prod_right'.congr (eq g hm)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hf hm.aemeasurable,lintegral_prod _ (hf.mul hm.aemeasurable)]
  exact lintegral_congr_ae (eq g hm)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.product

