import checks.PiSupermartingale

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


theorem budget [IsProbabilityMeasure Λ] (hm : AEMeasurable Y Λ)
    (hn : 0 ≤ᵐ[Λ] Y) (hc : 0 ≤ C) (hp : ∀ᵐ x ∂ν, IsProbabilityMeasure (Q x))
    (hb : ∀ᵐ x ∂ν, Budget (Q x) (fun y => Y (x,y)) C) : Budget Λ Y C := by
  refine budget_cap hm hn hc ?_
  have he := H.rule hm.ennreal_ofReal
  have hl : (∫⁻ p, ENNReal.ofReal C ∂Λ) = ENNReal.ofReal C := by simp
  rw [he.1,← hl,H.law _ measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hp,hb] with x hx h
  refine mul_le_mul_right ?_ _
  rw [← ofReal_integral_eq_lintegral_ofReal h.int h.nn,lintegral_const,measure_univ,mul_one]
  exact ENNReal.ofReal_le_ofReal h.le

end WeightedLaw
end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.budget

