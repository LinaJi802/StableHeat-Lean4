import checks.GaussianResidual

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat

variable {a d C t : ℝ}

lemma upper_pos (ht : 0 < t) (hC : 0 < C) (a d x : ℝ) : 0 < upperTrial a d C t x := by
  rw [upperTrial_formula ht]
  positivity

lemma upper_power (ha : 1 < a) (ht : 0 < t) (hC : 0 < C) (d x : ℝ) :
    upperTrial a d C t x ^ a = upperTrial a d C t x / t *
      (C^(a-1)*exp (-(a-1)*d*x^2/t)) := by
  have h := upper_pos ht hC a d x
  have e : upperTrial a d C t x ^ (a-1) =
      C^(a-1)*t⁻¹*exp (-(a-1)*d*x^2/t) := by
    rw [upperTrial_formula ht,mul_rpow (by positivity) (exp_pos _).le,
      mul_rpow hC.le (by positivity),← rpow_mul ht.le,neg_mul, p_mul ha,rpow_neg_one,
      ← exp_mul,show -d*x^2/t*(a-1) = -(a-1)*d*x^2/t by ring]
  rw [show upperTrial a d C t x ^ a = upperTrial a d C t x ^ (a-1) *
    upperTrial a d C t x by rw [← rpow_add_one h.ne',sub_add_cancel],e]
  ring

/-- The normalized residual at lines 578–581. -/
theorem upper_residual (ha : 1 < a) (ht : 0 < t) (hC : 0 < C) (d x : ℝ) :
    (parabolic (upperTrial a d C) t x + upperTrial a d C t x ^ a) * t /
      upperTrial a d C t x =
      -1/(a-1)+d+(d-2*d^2)*x^2/t+C^(a-1)*exp (-(a-1)*d*x^2/t) := by
  rw [gaussian_residual ht, upper_power ha ht hC,← mul_add,
    mul_right_comm _ _ t,div_mul_cancel₀ _ ht.ne',
    mul_div_cancel_left₀ _ (upper_pos ht hC a d x).ne',neg_div]
  rfl

/-- A fixed threshold works at every spatial coordinate. -/
lemma upper_constant (ha : 1 < a) (hd : d ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C₀ > 0, ∀ C ≥ C₀, ∀ z ≥ 0,
      0 ≤ -1/(a-1)+d+(d-2*d^2)*z+C^(a-1)*exp (-(a-1)*d*z) := by
  have hβ : 0 < d - 2*d^2 := by nlinarith [hd.1,hd.2]
  have hp : 0 < 1/(a-1) := by exact one_div_pos.mpr (sub_pos.mpr ha)
  let R := (1/(a-1))/(d-2*d^2)
  let A := (1/(a-1))*exp ((a-1)*d*R)
  have hA : 0 < A := mul_pos hp (exp_pos _)
  have h₁ := sub_pos.mpr ha
  refine ⟨A^(1/(a-1)),rpow_pos_of_pos hA _,?_⟩
  intro C hC z hz
  have H := rpow_le_rpow (rpow_pos_of_pos hA _).le hC h₁.le
  rw [← rpow_mul hA.le,one_div,inv_mul_cancel₀ h₁.ne',rpow_one] at H
  rw [neg_div]
  rcases le_total R z with h|h
  · have h' : 1/(a-1) ≤ z*(d-2*d^2) := (div_le_iff₀ hβ).mp h
    linarith [hd.1, mul_pos (hA.trans_le H) (exp_pos (-(a-1)*d*z))]
  · have e : exp (-((a-1)*d*R)) ≤ exp (-(a-1)*d*z) := by
      rw [exp_le_exp, neg_mul,neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left h (mul_nonneg h₁.le hd.1.le))
    have j := mul_le_mul H e (exp_pos _).le (hA.le.trans H)
    dsimp only [A] at j
    rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at j
    linarith [hd.1,mul_nonneg hβ.le hz]

end Details

end Manuscript

#print axioms Manuscript.Details.upper_power
#print axioms Manuscript.Details.upper_residual
#print axioms Manuscript.Details.upper_constant

