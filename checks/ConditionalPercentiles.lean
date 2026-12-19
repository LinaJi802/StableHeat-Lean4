import checks.UnmarkedInformation
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

/-- Conditional marking theorem for the candidate ranks. This is an equality
of conditional probabilities for *every* finite set of ranks and all Borel
rectangles. Missing ranks are excluded by the same event on both sides. -/
theorem conditional_uniforms (ha : a ∈ Ioo (1:ℝ) 2) (j : ℕ) (I : Finset ℕ)
    {D : ℕ → Set ℝ} (hD : ∀ i, MeasurableSet (D i)) :
    condLExp (givenSkeleton a j) (sample a)
        (((Prod.fst ⁻¹' markRectangle a j I D) ∩ allPresent a j I).indicator
          (fun _ => (1 : ℝ≥0∞))) =ᵐ[sample a]
      (allPresent a j I).indicator (fun _ => ∏ i ∈ I, uniform (D i)) := by
  have hk := allPresent_known a j I
  have hm := givenSkeleton_le a j
  have h₀ := hm _ hk
  have h₁ : MeasurableSet ((Prod.fst ⁻¹' markRectangle a j I D) ∩ allPresent a j I) :=
    (measurable_fst (markRectangle_meas hD a j I)).inter h₀
  refine (ae_eq_condLExp hm (sample a) _ (measurable_const.indicator hk) ?_).symm
  intro A hA
  rw [lintegral_indicator h₀,lintegral_indicator h₁,
    Measure.restrict_restrict h₀,Measure.restrict_restrict h₁,
    setLIntegral_const,setLIntegral_const,one_mul,inter_assoc]
  exact (rectangle_given ha hD (hk.inter hA) inter_subset_left).symm

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.conditional_uniforms

