import checks.WeightedLaw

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

lemma measurable_section {Z : Type*} [MeasurableSpace Z] {f : I × Ω → Z}
    (hf : AEMeasurable f Λ) :
    ∀ᵐ x ∂ν, AEMeasurable (fun y => f (x,y)) (Q x) := by
  filter_upwards [H.sections hf.ae_eq_mk] with x hx
  exact ((hf.measurable_mk.comp ((measurable_const (a := x)).prodMk measurable_id')).aemeasurable).congr
    (hx.mono fun _ h => h.symm)

lemma rule (hf : AEMeasurable F Λ) :
    (∫⁻ p, F p ∂Λ) = (∫⁻ x, w x * ∫⁻ y, F (x,y) ∂Q x ∂ν) ∧
      AEMeasurable (fun x => w x * ∫⁻ y, F (x,y) ∂Q x) ν := by
  have he : (fun x => w x * ∫⁻ y, F (x,y) ∂Q x) =ᵐ[ν]
      (fun x => w x * ∫⁻ y, hf.mk F (x,y) ∂Q x) := by
    filter_upwards [H.sections hf.ae_eq_mk] with x hx
    rw [lintegral_congr_ae hx]
  rw [lintegral_congr_ae hf.ae_eq_mk,lintegral_congr_ae he]
  exact ⟨H.law _ hf.measurable_mk,(H.read _ hf.measurable_mk).congr he.symm⟩

lemma mass (hA : NullMeasurableSet A Λ) :
    Λ A = ∫⁻ x, w x * Q x {y | (x,y) ∈ A} ∂ν := by
  rw [← measure_congr hA.toMeasurable_ae_eq,H.event (measurableSet_toMeasurable _ _)]
  apply lintegral_congr_ae
  filter_upwards [H.sections hA.toMeasurable_ae_eq] with x hx
  exact congrArg (w x * ·) (measure_congr hx)

lemma join {U : I × Ω → Prop} (hm : NullMeasurableSet {p | U p} Λ)
    (hu : ∀ᵐ x ∂ν, ∀ᵐ y ∂Q x, U (x,y)) : ∀ᵐ p ∂Λ, U p := by
  rw [ae_iff,H.mass (show NullMeasurableSet {p | ¬ U p} Λ from hm.compl)]
  apply (lintegral_congr_ae (g := fun _ => 0) _).trans (by simp)
  filter_upwards [hu] with x hx
  rw [ae_iff] at hx
  exact (congrArg (w x * ·) hx).trans (mul_zero _)

end WeightedLaw

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.measurable_section
#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.rule
#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.mass
#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.join

