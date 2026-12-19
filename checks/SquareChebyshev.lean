import checks.SquareIncrement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Squares
open StableHeat
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℝ} {J k n j : ℕ} {C R δ η : ℝ} {X Y : Ω → ℝ}
open Block
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma maximum_square (hc : 0 ≤ C)
    (hd : ∀ j ∈ Icc 1 J, normBound P (D j) C)
    (hs : ∀ j ∈ Icc 1 J, normBound P (sumThrough D j) (C*√j)) (k : ℕ) :
    Integrable (fun w => peak (pad D J) k w ^ 2) P ∧
    (∫ w, peak (pad D J) k w ^ 2 ∂P) ≤ (C*(3*k+1))^2 := by
  obtain ⟨hi,h₁,h₂⟩ := square_maximum hc hd hs k
  have ht := h₁.trans h₂
  rw [root hi] at ht
  exact ⟨hi,(sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) ht 2)⟩

theorem peak_chebyshev (hc : 0 ≤ C)
    (hd : ∀ j ∈ Icc 1 J, normBound P (D j) C)
    (hs : ∀ j ∈ Icc 1 J, normBound P (sumThrough D j) (C*√j))
    (hδ : 0 < δ) (hk : 1 ≤ k) :
    P.real {w | δ*(k:ℝ)^2/2 < peak (pad D J) k w} ≤
      64*C^2/(δ^2*(k:ℝ)^2) := by
  obtain ⟨hi,hb⟩ := maximum_square hc hd hs k
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₀ : 0 < (k:ℝ) := zero_lt_one.trans_le hk'
  have hp : (0:ℝ) < δ*(k:ℝ)^2/2 := by positivity
  have hv : 0 ≤ᵐ[P] (fun w => peak (pad D J) k w ^ 2) := ae_of_all P fun _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)).trans
    ((mul_meas_ge_le_integral_of_nonneg hv hi _).trans (hb.trans ?_))
  · exact fun w hw => pow_le_pow_left₀ hp.le (le_of_lt hw) 2
  · refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (show 3*(k:ℝ)+1 ≤ 4*k by linarith) hc) 2).trans_eq ?_
    field_simp
    ring

end Squares

end Manuscript

#print axioms Manuscript.Squares.maximum_square
#print axioms Manuscript.Squares.peak_chebyshev

