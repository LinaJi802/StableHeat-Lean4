import checks.FreeKernelNorm

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
theorem smooth_energy (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (t x) :
    P s (deficit a t) x ≤ (kernelSize s/Form.Z) * ‖state ha t‖ *
      exp (-(x^2)/(2*(s+2))) := by
  rw [P_density (deficit_continuous ha t).measurable hs,
    div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' Form.Z_pos]
  refine (weighted_CS ha t (kernel_mem hs x)).trans_eq ?_
  rw [kernel_norm hs,mul_right_comm]

theorem final_interval (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A) (t x) :
    deficit a (t+A) x ≤ exp (A*p a) * (kernelSize (exp A-1)/Form.Z) * ‖state ha t‖ *
      exp (-exp A*x^2/(2*(exp A+1))) := by
  apply (free_kernel ha hA t x).trans
  have h := smooth_energy ha (lag_pos hA) t (√(exp A)*x)
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [mul_pow,sq_sqrt (exp_pos _).le,show exp A-1+2 = exp A+1 by ring,neg_mul]
  ring

theorem lag_decay (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A) :
    ∃ C > 0, ∀ t ≥ A, ∀ x : ℝ, deficit a t x ≤
      C*exp (-decayRate a*t)*exp (-exp A*x^2/(2*(exp A+1))) := by
  obtain ⟨B,hB,h⟩ := full_rate ha
  let D := exp (A*p a) * (kernelSize (exp A-1)/Form.Z)
  have hD : 0 < D := mul_pos (exp_pos _)
    (div_pos (kernelSize_pos (lag_pos hA)) Form.Z_pos)
  refine ⟨D*B*exp (decayRate a*A),by positivity,fun t ht x => ?_⟩
  have h' := final_interval ha hA (t-A) x
  rw [sub_add_cancel] at h'
  refine h'.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left (h _ (sub_nonneg.mpr ht)) hD.le).trans_eq ?_
  rw [mul_assoc (D*B),← exp_add]
  ring_nf

end Projection

end Manuscript

#print axioms Manuscript.Projection.smooth_energy
#print axioms Manuscript.Projection.final_interval
#print axioms Manuscript.Projection.lag_decay

