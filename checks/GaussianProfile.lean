import StableHeat.Spectral

noncomputable section
namespace StableHeat.Formulas
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

/-- The bounds and ordinary differential equation in (2.6).
The Gaussian estimate extends to every smaller exponent. -/
theorem profile (a : ℝ) (ha : a ∈ Ioo (1:ℝ) 2) (d : ℝ) (hd : d < 1/2) :
    ∃ C > 0, ∀ x : ℝ,
      ((1/(a-1)-1/2)^(1/(a-1)) * exp (-(x^2)/2) ≤ F a x ∧
        F a x ≤ C * exp (-d*x^2)) ∧
      1/2 * (deriv (deriv (F a)) x + x*deriv (F a) x) + F a x/(a-1) = F a x ^ a := by
  have hs := spectral.1 a ha
  obtain ⟨C,hC,h⟩ := hs.upper_bound (max d (3/8))
    (lt_max_of_lt_right (by norm_num)) (max_lt hd (by norm_num))
  refine ⟨C,hC,fun x => ⟨⟨hs.lower_bound x,(h x).trans ?_⟩,hs.ode x⟩⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (sq_nonneg _))) hC.le

end StableHeat.Formulas

#print axioms StableHeat.Formulas.profile

