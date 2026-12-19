import checks.SpanIntegration

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {F G : (ℝ → ℝ) → ℝ → ℝ} {j : ℝ → ℝ} {b : ℝ}

structure WeightRule (s u b : ℝ) (F G : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  start : ∀ j, F j s = b
  formula : ∃ A : ℝ × ℝ × ℝ → ℝ, Measurable A ∧
    ∀ j x, G j x = A (x,Sampling.debit s j x,j x)
  curve : ∀ {t : ℝ} {j : ℝ → ℝ}, s ≤ t → t ≤ u → IntegrableOn j (Ioc s t) →
    (∀ᵐ x ∂volume.restrict (Ioc s t), 0 ≤ j x) →
    Scalar s t (F j) (G j) ∧ (∫ x in Ioc s t, |G j x|) ≤ 2

variable (hw : WeightRule s u b F G) (ht : t ≤ u) (hi : IntegrableOn j (Ioc s t))
    (hn : ∀ᵐ x ∂volume.restrict (Ioc s t), 0 ≤ j x)
include hw ht hi hn

lemma WeightRule.int :
    IntegrableOn (G j) (Ioc s t) ∧ (∫ x in Ioc s t, |G j x|) ≤ 2 := by
  rcases le_total s t with h|h
  · obtain ⟨he,hh⟩ := hw.curve h ht hi hn
    exact ⟨he.int h,hh⟩
  simp [Ioc_eq_empty_of_le h]

lemma WeightRule.value (hr : r ∈ Icc s t) :
    b + (∫ x in Ioc s r, G j x) = F j r := by
  have hx := (hw.curve (hr.1.trans hr.2) ht hi hn).1.on le_rfl hr.1 hr.2
  rw [hx.integral hr.1,hw.start]; ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightRule.int
#print axioms StableHeat.Growth.Sampling.Quadratic.WeightRule.value

