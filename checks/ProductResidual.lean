import checks.GaussianResidual

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Linear

lemma kernel_zoom (t x : ℝ) :
    K t x = Form.Z / √t * Linear.E (1/2) (x/√t) := by
  rcases le_or_gt t 0 with ht|ht
  · simp [K,sqrt_eq_zero_of_nonpos ht]
  rw [K,Linear.E,div_pow,sq_sqrt ht.le]
  congr 2
  ring

lemma front_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Form.Z / √s)
      (-(Form.Z / √t)/(2*t)) t := by
  have h : HasDerivAt (fun s : ℝ => √s) (1/(2*√t)) t := by
    simpa using hasDerivAt_sqrt ht.ne'
  apply ((hasDerivAt_const t Form.Z).div h (sqrt_pos_of_pos ht).ne').congr_deriv
  field_simp
  rw [sq_sqrt ht.le]
  ring

theorem product_residual {b : ℝ → ℝ} {t z : ℝ}
    (ht : 0 < t) (hb : HasDerivAt b z t) (x : ℝ) :
    parabolic (fun s y => b s * K s y) t x = z * K t x := by
  have e : (fun s y => b s * K s y) =
      zoom (b * (fun s => Form.Z / √s)) (Linear.E (1/2)) := by
    funext s y
    rw [kernel_zoom,zoom,Pi.mul_apply,mul_assoc]
  rw [e,zoom_residual ht (hb.mul (front_derivative ht)) (dE _) (ddE _),kernel_zoom]
  simp only [Pi.mul_apply]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.kernel_zoom
#print axioms Manuscript.Details.front_derivative
#print axioms Manuscript.Details.product_residual

