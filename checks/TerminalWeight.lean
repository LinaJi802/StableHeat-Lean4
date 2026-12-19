import checks.GlobalLikelihood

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

lemma indicator_weight (Q : Measure Ω) (hA : MeasurableSet[ℱ s] A) :
    Weight ℱ Q s (A.indicator fun _ => (1:ℝ)) := by
  refine ⟨measurable_const.indicator hA,1,ae_of_all _ fun w => ?_⟩
  by_cases h : w ∈ A <;> simp [h]

lemma value_event (Q : Measure Ω) (X : Track Ω) (s t : ℝ) (hA : MeasurableSet A) :
    value Q s t (A.indicator fun _ => (1:ℝ)) X = ∫ w in A, move X w s t ∂Q := by
  rw [← integral_indicator hA]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by by_cases h : w ∈ A <;> simp [h]

lemma Process.terminal [IsFiniteMeasure Q] (hx : Process Q N T ρ X X₀ 0 J)
    (hn : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, 0 ≤ X r w)
    (hs : s ∈ Icc (0:ℝ) T) (hA : MeasurableSet[ℱ s] A) :
    (Q.withDensity (high X T)) A = ∫⁻ w in A, high X s w ∂Q := by
  have ht : T ∈ Icc (0:ℝ) T := ⟨hs.1.trans hs.2,le_rfl⟩
  have h₁ := (hx.trace.weight hs).int.integrableOn (s := A)
  have h₂ := (hx.trace.weight ht).int.integrableOn (s := A)
  have he := hx.mean.law _ _ hs.1 hs.2 le_rfl _ (indicator_weight Q hA)
  rw [value_event _ _ _ _ (ℱ.le _ _ hA)] at he
  simp only [move,integral_sub h₂ h₁,bill,Pi.zero_apply,mul_zero,integral_zero,sub_eq_zero] at he
  rw [withDensity_apply _ (ℱ.le _ _ hA)]
  unfold high
  rw [← ofReal_integral_eq_lintegral_ofReal h₂ (ae_restrict_of_ae (hn.mono fun _ hw => hw _ ht)),
    ← ofReal_integral_eq_lintegral_ofReal h₁ (ae_restrict_of_ae (hn.mono fun _ hw => hw _ hs)),he]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.value_event
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.terminal

