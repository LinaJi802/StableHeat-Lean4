import checks.SquareMaximum

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Squares
open StableHeat
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℝ} {J k n j : ℕ} {C R δ η : ℝ} {X Y : Ω → ℝ}

theorem square_triangle (hd : ∀ j ≥ 1, normBound P (D j) C)
    (hs : ∀ n, normBound P (sumThrough D n) (C*√n)) (k : ℕ) :
    Integrable (fun w => peak D k w ^ 2) P ∧
    norm₂ P (peak D k) ≤ norm₂ P (sumThrough D (k^2)) +
      ∑ j ∈ Finset.Ico (k^2) ((k+1)^2), norm₂ P (D (j+1)) := by
  let F := fun w => |sumThrough D (k^2) w|
  let G := fun j w => |D (j+1) w|
  let s := Finset.Ico (k^2) ((k+1)^2)
  have hf : MemLp F 2 P := absolute_member (hs _).1
  have hg (j) : MemLp (G j) 2 P := absolute_member (hd _ (Nat.succ_pos j)).1
  have hp (w) : ‖peak D k w‖ ≤ (F + ∑ j ∈ s, G j) w := by
    rw [Real.norm_eq_abs,abs_of_nonneg (peak_nonneg ..),Pi.add_apply,Finset.sum_apply]
    exact peak_le D k w
  have hm := peak_meas hs k
  refine ⟨((hf.add (memLp_finsetSum' s (fun j _ => hg j))).mono' hm
    (ae_of_all P hp)).integrable_sq,?_⟩
  have hu : eLpNorm (peak D k) 2 P ≤ eLpNorm F 2 P + ∑ j ∈ s, eLpNorm (G j) 2 P := by
    refine (eLpNorm_mono hm (g := F + ∑ j ∈ s, G j)
      (fun w => (hp w).trans (le_abs_self _))).trans ?_
    exact (eLpNorm_add_le (by norm_num)).trans
      (add_le_add le_rfl (eLpNorm_sum_le (by norm_num)))
  have h₁ := hf.eLpNorm_ne_top
  have h₂ (j) (_ : j ∈ s) := (hg j).eLpNorm_ne_top
  have hv := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁,ENNReal.sum_ne_top.mpr h₂⟩) hu
  rw [ENNReal.toReal_add h₁ (ENNReal.sum_ne_top.mpr h₂),ENNReal.toReal_sum h₂] at hv
  have he : (fun w => |peak D k w|) = peak D k :=
    funext fun w => abs_of_nonneg (peak_nonneg ..)
  rw [norm₂,he]
  exact hv

end Squares

end Manuscript

#print axioms Manuscript.Squares.square_triangle

