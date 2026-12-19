import StableHeat.Both.Kernels

noncomputable section
namespace StableHeat.Both
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Geometric

/-- Simultaneous bounds with a single pair of constants in (2.23). -/
theorem both_kernels {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) :
    ∃ c > 0, ∃ C > 0, ∀ x : ℝ,
      (c*K 1 x ≤ F a x ∧ F a x ≤ C*K 2 x) ∧
      (c*K 1 x ≤ G E x ∧ G E x ≤ C*K 2 x) := by
  obtain ⟨A,hA,hu⟩ := F_upper ha
  obtain ⟨B,hB,hv⟩ := G_upper E
  refine ⟨min (lowerF a) (lowerG E),lt_min (lowerF_pos ha) (lowerG_pos E),
    max A B,lt_max_of_lt_left hA,fun x => ?_⟩
  have h₁ := (K1_pos x).le
  have h₂ := (K_pos (by norm_num : (0:ℝ) < 2) x).le
  exact ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) h₁).trans (F_lower ha x),
    (hu x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h₂)⟩,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) h₁).trans (G_lower E x),
    (hv x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h₂)⟩

end StableHeat.Both

#print axioms StableHeat.Both.both_kernels

