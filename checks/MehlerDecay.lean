import checks.TimeTwo

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form
variable {a b c d q r l t s T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {U V : GaussianSpace}

def mehlerC := √(1/√(1-exp (-2)))

theorem mehler_decay (U : GaussianSpace) (z) :
    exp (-(z^2)/2) * |avg (exp (-(1/2))) (1-exp (-1)) U z| ≤
      mehlerC * exp (-(z^2)/(2*(1+exp (-1)))) * ‖U‖ := by
  obtain ⟨h1,_,h3,_⟩ := unit_mehler
  have hq := (exp_pos (-(1/2))).le
  have he : exp (-(1/2))^2+(1-exp (-1)) = 1 := by rw [h1]; ring
  have hh := avg_schwarz h3 he hq U z
  rw [← ratio_square h3 he hq,time_two] at hh
  unfold mehlerC
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),← weight_power]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)

end StableHeat.Gap

#print axioms StableHeat.Gap.mehler_decay

