import checks.SmoothBell
import checks.UniformProfileSlopes
import checks.GuardProfile


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def decaysTwo (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ ∃ C > 0, ∀ x : ℝ,
    |φ x| + |deriv φ x| + |deriv (deriv φ) x| ≤ C * exp (-(x^2)/8)

lemma absorb_square (x : ℝ) :
    (1+x^2) * exp (-(x^2)/4) ≤ 8 * exp (-(x^2)/8) := by
  have h : 1+x^2 ≤ 8 * exp (x^2/8) := by linarith [add_one_le_exp (x^2/8)]
  apply (mul_le_mul_of_nonneg_right h (exp_pos (-(x^2)/4)).le).trans_eq
  rw [mul_assoc,← exp_add]
  ring_nf

lemma bell_decays : decaysTwo bell := by
  refine ⟨by unfold bell; fun_prop,3 * 8,by norm_num,fun x => ?_⟩
  have hp : 0 ≤ bell x := (exp_pos _).le
  have h₁ : |x| ≤ 1+x^2 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)])
  have h₂ : |x^2/4-1/2| ≤ 1+x^2 :=
    abs_le.mpr (by constructor <;> nlinarith [sq_nonneg x])
  change |bell x| + _ + |lap bell x| ≤ _
  rw [bell_deriv,Quadratic.bell_second,abs_mul,abs_mul,abs_of_nonneg hp,
    abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := absorb_square x
  change (1+x^2)*bell x ≤ _ at h
  linarith only [h,hp,mul_le_mul_of_nonneg_right h₁ hp,
    mul_le_mul_of_nonneg_right h₂ hp,mul_nonneg (sq_nonneg x) hp]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.absorb_square
#print axioms StableHeat.Growth.Sampling.bell_decays

