import checks.RealTwoNorm

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Squares
open StableHeat
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℝ} {J k n j : ℕ} {C R δ η : ℝ} {X Y : Ω → ℝ}

def pad (D : ℕ → Ω → ℝ) (J j : ℕ) := if j ≤ J then D j else 0

omit [MeasurableSpace Ω] in
lemma pad_sum (D : ℕ → Ω → ℝ) (J n : ℕ) :
    sumThrough (pad D J) n = sumThrough D (min n J) := by
  ext w
  induction n with
  | zero => simp [sumThrough]
  | succ n ih =>
    by_cases h : n+1 ≤ J
    · rw [min_eq_left h]
      rw [min_eq_left (by omega)] at ih
      unfold sumThrough at *
      rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,pad,ite_eq_left h]
    · rw [min_eq_right (by omega)]
      rw [min_eq_right (by omega)] at ih
      unfold sumThrough at *
      rw [Finset.sum_range_succ,ih,pad,ite_eq_right h,Pi.zero_apply,add_zero]

lemma pad_bounds (hc : 0 ≤ C)
    (hd : ∀ j ∈ Icc 1 J, normBound P (D j) C)
    (hs : ∀ j ∈ Icc 1 J, normBound P (sumThrough D j) (C*√j)) :
    (∀ j ≥ 1, normBound P (pad D J j) C) ∧
      ∀ n, normBound P (sumThrough (pad D J) n) (C*√n) := by
  constructor
  · intro j hj
    by_cases h : j ≤ J
    · rw [pad,ite_eq_left h]
      exact hd _ ⟨hj,h⟩
    · simpa [pad,h,normBound] using hc
  intro n
  rw [pad_sum]
  by_cases h : 1 ≤ min n J
  · have hv := hs _ ⟨h,min_le_right n J⟩
    exact ⟨hv.1,hv.2.trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by exact_mod_cast min_le_left n J)) hc)⟩
  · rw [show min n J = 0 by omega]
    simpa [sumThrough,normBound] using mul_nonneg hc (sqrt_nonneg (n:ℝ))

end Squares

end Manuscript

#print axioms Manuscript.Squares.pad_sum
#print axioms Manuscript.Squares.pad_bounds

