import checks.Diagonal

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form
variable {a b c d q r l t s T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {U V : GaussianSpace}

lemma unit_mehler :
    exp (-(1/2))^2 = exp (-1) ∧ exp (-1)^2 = exp (-2) ∧
    0 < 1-exp (-1) ∧ 0 < 1-exp (-2) := by
  refine ⟨?_,?_,sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)),
    sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))⟩ <;>
    rw [sq,← exp_add] <;> congr 1 <;> norm_num

theorem time_two (z) :
    normSq (ratio (exp (-(1/2))) (1-exp (-1)) z) =
      1 / √(1-exp (-2)) * exp (z^2/(1+exp 1)) := by
  obtain ⟨h1,h2,h3,h4⟩ := unit_mehler
  rw [ratio_square h3 (by rw [h1]; ring) (exp_pos _).le,h1,
      diagonal_kernel (exp_pos _).le (by rw [h2]; exact h4),h2]
  congr 2
  rw [exp_neg]
  field_simp
  ring

lemma weight_power (z : ℝ) :
    exp (-(z^2)/2)^2 * exp (z^2/(1+exp 1)) =
      exp (-(z^2)/(2*(1+exp (-1))))^2 := by
  simp only [sq,← exp_add, exp_neg 1]
  congr 1
  field_simp
  ring

end StableHeat.Gap

#print axioms StableHeat.Gap.time_two
#print axioms StableHeat.Gap.weight_power

