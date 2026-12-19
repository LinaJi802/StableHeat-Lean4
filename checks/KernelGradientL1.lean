import checks.SpatialKernelSlope

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}

lemma kernel_slope_abs (ht : 0 < t) (x : ℝ) :
    |deriv (Heat.K t) x| = t⁻¹ * (Heat.K t x * |x|) := by
  rw [(kernel_spatial ht _).deriv,abs_mul,abs_neg,abs_of_pos (K_pos ht x),abs_div,
    abs_of_pos ht]
  ring

/-- Line 474. An exact L¹ value for the space derivative. -/
theorem spatial_kernel_integral (ht : 0 < t) :
    Integrable (fun x => |deriv (Heat.K t) x|) ∧
    (∫ x, |deriv (Heat.K t) x|) = normalAbs / √t := by
  have he : (∫ x, |deriv (Heat.K t) x|) = normalAbs / √t := by
    simp_rw [kernel_slope_abs ht]
    rw [integral_const_mul,kernel_first_abs ht]
    field_simp
    rw [Real.sq_sqrt ht.le]
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne
    (div_pos normalAbs_pos (Real.sqrt_pos.mpr ht)).ne'),he⟩

end Details

end Manuscript

#print axioms Manuscript.Details.kernel_slope_abs
#print axioms Manuscript.Details.spatial_kernel_integral

