import checks.QuadraticKernel

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

def squareKernel (a d r : ℝ) := r^2 * (r^(-1-a) - (r+d)^(-1-a))

lemma squareKernel_eq (a d : ℝ) :
    (∫ r, r^2 * kernelGap a d r ∂positives) =
      cAlpha a * ∫ r in Ioi (0:ℝ), squareKernel a d r := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only [kernelGap,kernelDensity,squareKernel]
  rw [add_zero]
  ring

theorem squareKernel_integral (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    IntegrableOn (squareKernel a d) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), squareKernel a d r) = 2*d^(2-a)/(a*(a-1)*(2-a)) := by
  have hp := zero_lt_one.trans ha.1
  have h₁ := sub_pos.mpr ha.1
  have h₂ := sub_pos.mpr ha.2
  have hc := Levy.c_pos ha
  have he := (squareKernel_eq a d).symm.trans (kernel_square_mass ha hd).2
  have ht : (∫ r in Ioi (0:ℝ), squareKernel a d r) =
      2*d^(2-a)/(a*(a-1)*(2-a)) := by
    apply mul_left_cancel₀ hc.ne'
    rw [he,mixed,Cut.err]
    field_simp
    ring
  have hz : 0 < 2*d^(2-a)/(a*(a-1)*(2-a)) :=
    div_pos (mul_pos (by norm_num) (rpow_pos_of_pos hd _)) (mul_pos (mul_pos hp h₁) h₂)
  exact ⟨Integrable.of_integral_ne_zero (ht.trans_ne hz.ne'),ht⟩

theorem laplace_quadratic (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hv : 0 ≤ v) :
    0 ≤ v^a - Statement.cutExponent a d v ∧
    v^a - Statement.cutExponent a d v ≤ cAlpha a * v^2 / 2 *
      ∫ r in Ioi (0:ℝ), r^2 * (r^(-1-a) - (r+d)^(-1-a)) := by
  rw [Statement.cutExponent_eq ha hd]
  refine ⟨(Cut.ψ_bounds ha hd hv).2.1,?_⟩
  obtain ⟨hi,he⟩ := laplace_gap ha hd hv
  have hj := (kernel_square_mass ha hd).1.const_mul (v^2/2)
  rw [← he]
  refine (integral_mono_ae hi hj ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    refine (mul_le_mul_of_nonneg_right (kappa_half (mul_nonneg hv (le_of_lt hr)))
      (gapWeight_nn ha hd.le hr)).trans_eq ?_
    ring
  · rw [integral_const_mul,squareKernel_eq]
    unfold squareKernel
    ring

end Details

end Manuscript

#print axioms Manuscript.Details.squareKernel_eq
#print axioms Manuscript.Details.squareKernel_integral
#print axioms Manuscript.Details.laplace_quadratic

