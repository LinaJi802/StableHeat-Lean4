import checks.WeightedSections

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

namespace WeightedLaw
variable (H : WeightedLaw Λ ν w Q)
include H

theorem change (hf : AEMeasurable F Λ) :
    WeightedLaw (Λ.withDensity F) ν w (fun x => (Q x).withDensity fun y => F (x,y)) := by
  have eq (g : I × Ω → ℝ≥0∞) (hg : Measurable g) :
      (fun x => w x * ∫⁻ y, (F*g) (x,y) ∂Q x) =ᵐ[ν]
      (fun x => w x * ∫⁻ y, g (x,y) ∂(Q x).withDensity (fun y => F (x,y))) := by
    filter_upwards [H.measurable_section hf] with x hx
    rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun y => g (x,y)) hx
      (hg.comp ((measurable_const (a := x)).prodMk measurable_id')).aemeasurable]
    rfl
  refine ⟨H.positive,H.finite,fun g hg => ?_,fun g hg => ?_⟩
  · exact (H.rule (hf.mul hg.aemeasurable)).2.congr (eq g hg)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hf hg.aemeasurable,
    (H.rule (hf.mul hg.aemeasurable)).1]
  exact lintegral_congr_ae (eq g hg)

lemma equal {Λ' : Measure (I × Ω)} {Q' : I → Measure Ω}
    (H' : WeightedLaw Λ' ν w Q') (hA : NullMeasurableSet A Λ) (hA' : NullMeasurableSet A Λ')
    (hh : ∀ᵐ x ∂ν, Q x {y | (x,y) ∈ A} = Q' x {y | (x,y) ∈ A}) :
    Λ A = Λ' A := by
  rw [H.mass hA,H'.mass hA']
  exact lintegral_congr_ae (hh.mono fun x hx => congrArg (w x * ·) hx)

end WeightedLaw

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.change
#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.equal

