import checks.ProfileFlow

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
def squareFactor (t : ℝ) := (Form.Z/√t)^2 / (Form.Z/√(t/2))

lemma squareFactor_pos (ht : 0 < t) : 0 < squareFactor t := by
  have := Form.Z_pos
  unfold squareFactor
  positivity

lemma kernel_sq (ht : 0 < t) (x) :
    Heat.K t x ^ 2 = squareFactor t * Heat.K (t/2) x := by
  have hh := div_pos Form.Z_pos (sqrt_pos_of_pos (half_pos ht))
  rw [Heat.K,Heat.K,mul_pow,sq (exp _),← exp_add,squareFactor,
    ← mul_assoc,div_mul_cancel₀ _ hh.ne']
  congr 2
  field_simp
  ring

lemma kernel_mem (ht : 0 < t) (x) : MemLp (fun y => Heat.K t (y-x)) 2 m := by
  obtain ⟨hm,C,h⟩ := K_bb ht x
  exact MemLp.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using h y)

theorem kernel_square_norm (ht : 0 < t) (x) :
    ‖entry (kernel_mem ht x)‖ ^ 2 = squareFactor t * Heat.K (1+t/2) x := by
  rw [norm_ae (entry_ae (kernel_mem ht x)),normSq]
  simp_rw [kernel_sq ht,integral_const_mul]
  have h := P_K zero_le_one (half_pos ht) 0 x
  simpa only [P,sqrt_one,one_mul,zero_add,zero_sub,K_even _ _] using
    congrArg (squareFactor t * ·) h

def kernelSize (t : ℝ) := √(squareFactor t * (Form.Z/√(1+t/2)))

lemma kernelSize_pos (ht : 0 < t) : 0 < kernelSize t := by
  have := Form.Z_pos
  have := squareFactor_pos ht
  unfold kernelSize
  positivity

theorem kernel_norm (ht : 0 < t) (x) :
    ‖entry (kernel_mem ht x)‖ = kernelSize t * exp (-(x^2)/(2*(t+2))) := by
  rw [← sqrt_sq (norm_nonneg (entry (kernel_mem ht x))),kernel_square_norm ht,
    Heat.K,← mul_assoc,sqrt_mul (mul_nonneg (squareFactor_pos ht).le
    (div_nonneg Form.Z_pos.le (sqrt_nonneg _))),← exp_half,kernelSize]
  congr 2
  field_simp
  ring

end Projection

end Manuscript

#print axioms Manuscript.Projection.squareFactor_pos
#print axioms Manuscript.Projection.kernel_sq
#print axioms Manuscript.Projection.kernel_mem
#print axioms Manuscript.Projection.kernel_square_norm
#print axioms Manuscript.Projection.kernelSize_pos
#print axioms Manuscript.Projection.kernel_norm

