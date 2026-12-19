import checks.LowerAmplitude

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a L t : ℝ}

lemma kernel_center (t : ℝ) : K t 0 = Form.Z / √t := by simp [K]

lemma center_power (ht : 0 < t) (a : ℝ) :
    K t 0 ^ (a-1) = Form.Z ^ (a-1)*t^((1-a)/2) := by
  rw [kernel_center t,div_rpow Form.Z_pos.le (sqrt_nonneg _),sqrt_eq_rpow,
    ← rpow_mul ht.le,div_eq_mul_inv,← rpow_neg ht.le]
  congr 2
  ring

lemma bracket_derivative (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) (L : ℝ) :
    HasDerivAt (lowerBracket a L) ((a-1)*K t 0^(a-1)) t := by
  have h : 0 < (3-a)/2 := by linarith [ha.2]
  have e := (hasDerivAt_id' t).rpow_const (p := (3-a)/2) (.inl ht.ne')
  apply (((e.div_const ((3-a)/2)).const_mul ((a-1)*Form.Z^(a-1))).const_add (L^(1-a))).congr_deriv
  rw [center_power ht,show (3-a)/2-1=(1-a)/2 by ring]
  have h' : 0 < 3-a := by linarith [ha.2]
  field_simp

theorem amplitude_derivative (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (lowerAmplitude a L)
      (-(K t 0 ^ (a-1))*lowerAmplitude a L t ^ a) t := by
  have hi := bracket_positive ha hL ht
  apply ((bracket_derivative ha ht L).rpow_const (p := -p a) (.inl hi.ne')).congr_deriv
  rw [lowerAmplitude,← rpow_mul hi.le,
    show -p a*a = -p a-1 by linarith only [p_mul ha.1]]
  linear_combination -(lowerBracket a L t ^ (-p a-1) * K t 0 ^ (a-1)) * p_mul ha.1

end Details

end Manuscript

#print axioms Manuscript.Details.bracket_derivative
#print axioms Manuscript.Details.amplitude_derivative

