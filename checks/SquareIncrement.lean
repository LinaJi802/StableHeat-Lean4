import checks.SquareTriangle

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Squares
open StableHeat
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℝ} {J k n j : ℕ} {C R δ η : ℝ} {X Y : Ω → ℝ}

lemma count_increments (k : ℕ) :
    (Finset.Ico (k^2) ((k+1)^2)).card = 2*k+1 := by
  rw [Nat.card_Ico,show (k+1)^2 = k^2+(2*k+1) by ring,Nat.add_sub_cancel_left]

theorem square_maximum (hc : 0 ≤ C)
    (hd : ∀ j ∈ Icc 1 J, normBound P (D j) C)
    (hs : ∀ j ∈ Icc 1 J, normBound P (sumThrough D j) (C*√j)) (k : ℕ) :
    let F := pad D J
    let B := norm₂ P (sumThrough F (k^2)) +
      ∑ j ∈ Finset.Ico (k^2+1) ((k+1)^2+1), norm₂ P (F j)
    Integrable (fun w => peak F k w ^ 2) P ∧
    norm₂ P (peak F k) ≤ B ∧ B ≤ C * (3*k+1) := by
  dsimp only
  obtain ⟨hv,hw⟩ := pad_bounds hc hd hs
  obtain ⟨hi,hq⟩ := square_triangle hv hw k
  rw [← Finset.sum_Ico_add' (fun i => norm₂ P (pad D J i)) (k^2) ((k+1)^2) 1]
  refine ⟨hi,hq,?_⟩
  have ht := norm_bound (hw (k^2))
  rw [Nat.cast_pow,sqrt_sq (by positivity)] at ht
  refine (add_le_add ht (Finset.sum_le_sum (s := Finset.Ico (k^2) ((k+1)^2))
    (fun i _ => norm_bound (hv _ (Nat.succ_pos i))))).trans_eq ?_
  rw [Finset.sum_const,count_increments,nsmul_eq_mul]
  push_cast
  ring

end Squares

end Manuscript

#print axioms Manuscript.Squares.count_increments
#print axioms Manuscript.Squares.square_maximum

