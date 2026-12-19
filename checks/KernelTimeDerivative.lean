import checks.DominatedDerivatives
import checks.EmptyHeat

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)

def kernelSlope (t x : ℝ) :=
  (Form.Z / √t / t) * (exp (-(x^2)/(2*t)) * (x^2/(2*t)-1/2))

lemma kernel_slope (ht : 0 < t) (x) :
    HasDerivAt (fun r => Heat.K r x) (kernelSlope t x) t := by
  have hs := sqrt_pos.mpr ht
  have hu := ((hasDerivAt_id' t).sqrt ht.ne')
  have hv := (hasDerivAt_id' t).const_mul 2
  refine (((hasDerivAt_const t Form.Z).fun_div hu hs.ne').mul
    (((hasDerivAt_const t (-(x^2))).fun_div hv (by positivity)).exp)).congr_deriv ?_
  rw [kernelSlope]
  field_simp
  ring_nf
  simp only [sq_sqrt ht.le]
  ring

lemma kernel_derivative_bound (ht : 0 < t) (x) :
    ‖kernelSlope t x‖ ≤ Form.Z / √t / t := by
  let z := x^2/(2*t)
  have hz : 0 ≤ z := by unfold z; positivity
  have h₁ : |z-1/2| ≤ exp z := (abs_le.mpr
    (show -(z+1) ≤ z-1/2 ∧ z-1/2 ≤ z+1 by constructor <;> linarith)).trans (add_one_le_exp z)
  have h₂ := Form.Z_pos
  have h₃ : 0 ≤ Form.Z/√t/t := by positivity
  rw [Real.norm_eq_abs,kernelSlope,abs_mul,abs_of_nonneg h₃,abs_mul,abs_of_pos (exp_pos _),
    neg_div]
  refine mul_le_of_le_one_right h₃ ?_
  exact (mul_le_mul_of_nonneg_left h₁ (exp_pos (-z)).le).trans_eq
    (by rw [← exp_add,neg_add_cancel,exp_zero])

end Details

end Manuscript

#print axioms Manuscript.Details.kernel_slope
#print axioms Manuscript.Details.kernel_derivative_bound

