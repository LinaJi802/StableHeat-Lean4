import checks.WeightedSections

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

variable {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ} {Z : Δ → Measure Ω}
  {Λ : Measure (Δ × Ω)} {w : Δ → ℝ≥0∞} {A₁ : Set (Δ × Ω)}

lemma WeightedLaw.uniform_event [IsProbabilityMeasure Λ]
    (H : WeightedLaw Λ ν w Z) (hA : NullMeasurableSet A₁ Λ)
    (hz : ∀ᵐ x ∂ν, IsProbabilityMeasure (Z x))
    (hb : ∀ᵐ x ∂ν, (Z x).real {y | (x,y) ∈ A₁} ≤ B) (hp : 0 ≤ B) :
    Λ.real A₁ ≤ B := by
  have he : (∫⁻ x, w x ∂ν) = 1 := by
    have h := H.event MeasurableSet.univ
    rw [measure_univ] at h
    refine Eq.trans (lintegral_congr_ae ?_) h.symm
    filter_upwards [hz] with x hx
    simp
  have ht : Λ A₁ ≤ ENNReal.ofReal B := by
    rw [H.mass hA]
    calc
      _ ≤ ∫⁻ x, w x * ENNReal.ofReal B ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hz,hb] with x hx h
        have h₁ := ENNReal.ofReal_le_ofReal h
        rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h₁
        exact mul_le_mul_right h₁ _
      _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,he,one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal hp)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.uniform_event

