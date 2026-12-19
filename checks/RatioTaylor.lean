import checks.LogVariation

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {x y x' y' δ : ℝ}

def errCap (δ : ℝ) := max (2/δ^2) ((2*|log δ|+2*(1/δ))/(δ/2)^2)
def sqCap (δ : ℝ) := max (2*(2/δ)^2) ((2*|log δ|)^2/(δ/2)^2)

lemma cap_large (hd : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) (hx' : |x'-x| ≤ 1)
    (hy' : |y'-y| ≤ 1) (hu : |u| ≤ 2*|log δ|)
    (hb : ¬ (δ/2 ≤ x' ∧ δ/2 ≤ y')) :
    |u-1/x*(x'-x)-(-1/y)*(y'-y)| ≤ errCap δ*((x'-x)^2+(y'-y)^2) ∧
    u^2 ≤ sqCap δ*((x'-x)^2+(y'-y)^2) := by
  have h : (δ/2)^2 ≤ (x'-x)^2+(y'-y)^2 := by
    push Not at hb
    rcases lt_or_ge x' (δ/2) with hx₁|hx₁
    · have h₁ : δ/2 ≤ x-x' := by linarith
      nlinarith [pow_le_pow_left₀ (half_pos hd).le h₁ 2,sq_nonneg (y'-y)]
    · have h₁ : δ/2 ≤ y-y' := by linarith [hb hx₁]
      nlinarith [pow_le_pow_left₀ (half_pos hd).le h₁ 2,sq_nonneg (x'-x)]
  have hg : ∀ b z : ℝ, δ ≤ b → |z| ≤ 1 → |1/b*z| ≤ 1/δ := by
    intro b z hh hz
    rw [abs_mul,abs_of_pos (one_div_pos.mpr (hd.trans_le hh))]
    exact (mul_le_of_le_one_right (by exact (one_div_pos.mpr (hd.trans_le hh)).le) hz).trans
      (one_div_le_one_div_of_le hd hh)
  have hb' : ∀ e c : ℝ, 0 ≤ e → e/(δ/2)^2 ≤ c → e ≤ c*((x'-x)^2+(y'-y)^2) := by
    intro e c he hc
    exact (div_le_iff₀ ((sq_pos_of_pos (half_pos hd)).trans_le h)).mp
      ((div_le_div_of_nonneg_left he (by positivity) h).trans hc)
  constructor
  · refine le_trans ?_ (hb' _ _ (by positivity) (le_max_right _ _))
    refine (abs_sub _ _).trans ?_
    rw [neg_div,neg_mul,abs_neg]
    linarith only [hg x _ hx hx',hg y _ hy hy',hu,abs_sub u (1/x*(x'-x))]
  · rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans (hb' _ _ (sq_nonneg _) (le_max_right _ _))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.cap_large

