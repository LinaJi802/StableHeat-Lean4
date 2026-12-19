import checks.GaussianFourth
import checks.HeatGradient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}

def normalAbs := ∫ y : ℝ, |y| ∂Form.m

lemma normalAbs_pos : 0 < normalAbs := by
  have hi : Integrable (fun y : ℝ => |y|) Form.m := by
    simpa only [pow_one] using (Growth.gaussian_int 1).abs
  refine lt_of_le_of_ne (integral_nonneg (fun _ => abs_nonneg _)) fun h => ?_
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp h.symm
  have he : (∫ y : ℝ, y^2 ∂Form.m) = 0 := by
    rw [← integral_zero ℝ ℝ (μ := Form.m)]
    exact integral_congr_ae (hz.mono fun y hy => by
      simp only [abs_eq_zero.mp (show |y| = 0 from hy),zero_pow (by norm_num : 2 ≠ 0)])
  exact zero_ne_one (he.symm.trans Growth.gaussian_even.1)

lemma kernel_spatial (ht : 0 < t) (x : ℝ) :
    HasDerivAt (Heat.K t) (Heat.K t x * (-(x/t))) x := by
  have hd := (((((hasDerivAt_id' x).pow 2).neg).div_const (2*t)).exp).const_mul (Form.Z / √t)
  convert hd using 1
  · rfl
  norm_num [Heat.K]
  field_simp

lemma kernel_first_abs (ht : 0 < t) :
    (∫ x, Heat.K t x * |x|) = √t * normalAbs := by
  have he := Heat.P_density (f := fun x => |x|) (by fun_prop) ht 0
  simpa only [Heat.P,zero_add,sub_zero,abs_mul,abs_of_nonneg (Real.sqrt_nonneg t),
    integral_const_mul,normalAbs] using he.symm

end Details

end Manuscript

#print axioms Manuscript.Details.normalAbs_pos
#print axioms Manuscript.Details.kernel_spatial
#print axioms Manuscript.Details.kernel_first_abs

