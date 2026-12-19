import checks.ProfileRegularity
import checks.CutoffDerivativeLemma


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

open Manuscript.Sobolev
variable {φ : ℝ → ℝ}


theorem decaysTwo.linear (h : decaysTwo φ) :
    ∃ A > 0, ∀ x, |x * φ x| ≤ A ∧ |x * deriv φ x| ≤ A := by
  obtain ⟨C,hC,hb⟩ := h.2
  refine ⟨8*C,by positivity,fun x => ?_⟩
  have hw : |x| ≤ 8 * exp (x^2/8) := by
    have h₀ : |x| ≤ x^2 + 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)])
    linarith [add_one_le_exp (x^2/8)]
  have ht := mul_le_mul hw (hb x) (by positivity) (by positivity)
  rw [mul_mul_mul_comm,← exp_add,show x^2/8 + -(x^2)/8 = 0 by ring,exp_zero,mul_one] at ht
  rw [abs_mul,abs_mul]
  exact ⟨(mul_le_mul_of_nonneg_left (by
    linarith [abs_nonneg (deriv φ x),abs_nonneg (deriv (deriv φ) x)] :
      |φ x| ≤ |φ x| + |deriv φ x| + |deriv (deriv φ) x|) (abs_nonneg x)).trans ht,
    (mul_le_mul_of_nonneg_left (by
      linarith [abs_nonneg (φ x),abs_nonneg (deriv (deriv φ) x)] :
      |deriv φ x| ≤ |φ x| + |deriv φ x| + |deriv (deriv φ) x|) (abs_nonneg x)).trans ht⟩

lemma screen_linear (hf : Smooth φ) (h : decaysTwo φ) :
    ∃ A : ℝ, ∀ n : ℕ, ∀ x, |x * deriv (screen n * φ) x| ≤ A := by
  obtain ⟨A,hA,hb⟩ := h.linear
  obtain ⟨B,hB⟩ := screen_slope
  refine ⟨B*A+A,fun n x => ?_⟩
  rw [deriv_mul ((screen_test n).smooth.diff x) (hf.diff x),
    show x * (deriv (screen n) x * φ x + screen n x * deriv φ x) =
      deriv (screen n) x * (x * φ x) + screen n x * (x * deriv φ x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (screen n x)]
  exact add_le_add (mul_le_mul (hB n x) (hb x).1 (abs_nonneg _) ((abs_nonneg _).trans (hB n x)))
    ((mul_le_of_le_one_left (abs_nonneg _) (screen_le n x)).trans (hb x).2)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.decaysTwo.linear
#print axioms StableHeat.Growth.Sampling.screen_linear

