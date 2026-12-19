import checks.StoppedSignature

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {x y x' y' δ : ℝ}

lemma exp_support (x y : ℝ) : exp x * (y-x) ≤ exp y-exp x := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rw [← Real.exp_add,show x+(y-x) = y by ring] at hh
  linarith only [hh]

lemma exp_bounds (hx : x ≤ B) (hy : y ≤ B) :
    |exp y-exp x - exp x*(y-x)| ≤ exp B * (y-x)^2 ∧
    (exp y-exp x)^2 ≤ (exp B)^2 * (y-x)^2 := by
  have h₁ := exp_support x y
  have h₂ : exp y-exp x ≤ exp y*(y-x) := by linarith only [exp_support y x]
  have h₃ : |exp y-exp x| ≤ exp B * |y-x| := by
    rcases le_total x y with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
      exact h₂.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) (sub_nonneg.mpr h))
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr hx) (sub_nonpos.mpr h)]
  constructor
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    calc
      _ ≤ (exp y-exp x)*(y-x) := by linarith only [h₂]
      _ ≤ |exp y-exp x| * |y-x| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ exp B*|y-x| * |y-x| := mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)
      _ = _ := by rw [mul_assoc,← sq,sq_abs]
  · simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₃ 2

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.exp_support
#print axioms StableHeat.Growth.Sampling.Quadratic.exp_bounds

