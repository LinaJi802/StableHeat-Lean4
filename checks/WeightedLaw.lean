import checks.JointSignature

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

/-- A disintegration with respect to a positive reference weight. -/
structure WeightedLaw (Λ : Measure (I × Ω)) (ν : Measure I)
    (w : I → ℝ≥0∞) (Q : I → Measure Ω) : Prop where
  positive : ∀ᵐ x ∂ν, w x ≠ 0
  finite : ∀ᵐ x ∂ν, w x ≠ ∞
  read : ∀ F : I × Ω → ℝ≥0∞, Measurable F →
    AEMeasurable (fun x => w x * ∫⁻ y, F (x,y) ∂Q x) ν
  law : ∀ F : I × Ω → ℝ≥0∞, Measurable F →
    (∫⁻ p, F p ∂Λ) = ∫⁻ x, w x * ∫⁻ y, F (x,y) ∂Q x ∂ν

namespace WeightedLaw
variable (H : WeightedLaw Λ ν w Q)
include H

lemma event_both (hA : MeasurableSet A) :
    Λ A = (∫⁻ x, w x * Q x {y | (x,y) ∈ A} ∂ν) ∧
      AEMeasurable (fun x => w x * Q x {y | (x,y) ∈ A}) ν := by
  have he := H.law _ ((measurable_const (a := (1:ℝ≥0∞))).indicator hA)
  rw [lintegral_indicator hA,setLIntegral_const,one_mul] at he
  suffices hk : (fun x => w x * ∫⁻ y, A.indicator (fun _ => (1:ℝ≥0∞)) (x,y) ∂Q x) =
      (fun x => w x * Q x {y | (x,y) ∈ A}) by
    rw [← hk]
    exact ⟨he,H.read _ ((measurable_const (a := (1:ℝ≥0∞))).indicator hA)⟩
  funext x
  have hm : MeasurableSet {y | (x,y) ∈ A} := hA.preimage (measurable_const.prodMk measurable_id')
  rw [show (fun y => A.indicator (fun _ => (1:ℝ≥0∞)) (x,y)) =
      {y | (x,y) ∈ A}.indicator (fun _ => 1) by
        funext y; by_cases h : (x,y) ∈ A <;> simp [h],
    lintegral_indicator hm,setLIntegral_const,one_mul]

lemma event (hA : MeasurableSet A) :
    Λ A = ∫⁻ x, w x * Q x {y | (x,y) ∈ A} ∂ν := (H.event_both hA).1

lemma sections {U : I × Ω → Prop} (hu : ∀ᵐ p ∂Λ, U p) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂Q x, U (x,y) := by
  obtain ⟨E,hE,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hu)
  rw [H.event hm] at h₀
  filter_upwards [H.positive,(lintegral_eq_zero_iff' (H.event_both hm).2).mp h₀] with x hx he
  exact ae_iff.mpr (measure_mono_null (fun y hy => hE (show ¬ U (x,y) from hy))
    ((mul_eq_zero.mp he).resolve_left hx))

end WeightedLaw

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.event
#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.sections

