import checks.HeatPreservesMass

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat

variable {a t : ℝ}

/-- The exact constant in the Lᵅ power of the Gaussian kernel. -/
def normFactor (a : ℝ) := Form.Z^(a-1) / √a

lemma normFactor_pos (ha : 0 < a) : 0 < normFactor a :=
  div_pos (rpow_pos_of_pos Form.Z_pos _) (sqrt_pos_of_pos ha)

lemma kernel_pow (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    K t x ^ a = normFactor a * t^((1-a)/2) * K (t/a) x := by
  have hz := Form.Z_pos
  have ha' := sqrt_pos_of_pos ha
  have ht' := sqrt_pos_of_pos ht
  have h : Form.Z ^ a = Form.Z ^ (a-1) * Form.Z := by
    rw [← rpow_add_one hz.ne',sub_add_cancel]
  have j : (√t)^a = (√t)*t^((a-1)/2) := by
    rw [sqrt_eq_rpow,← rpow_mul ht.le,← rpow_add ht]
    congr 1
    ring
  unfold K normFactor
  rw [mul_rpow (by positivity) (exp_pos _).le,div_rpow hz.le ht'.le,← exp_mul,
    sqrt_div ht.le,show -(x^2)/(2*(t/a)) = -(x^2)/(2*t)*a by field_simp,
    show (1-a)/2 = -((a-1)/2) by ring,rpow_neg ht.le,h,j]
  field_simp

theorem kernel_norm (ha : 0 < a) (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (K t x ^ a)) = ENNReal.ofReal (normFactor a * t^((1-a)/2)) := by
  have hm : 0 < normFactor a * t^((1-a)/2) :=
    mul_pos (normFactor_pos ha) (rpow_pos_of_pos ht _)
  have h := div_pos ht ha
  have hi : Integrable (K (t/a)) := by simpa using K_integrable h 0
  have he : (∫ x, K (t/a) x) = 1 := by simpa using K_mass h 0
  simp_rw [kernel_pow ha ht,ENNReal.ofReal_mul hm.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (K_pos h x).le),
    he,ENNReal.ofReal_one,mul_one]

end Details

end Manuscript

#print axioms Manuscript.Details.kernel_pow
#print axioms Manuscript.Details.kernel_norm

