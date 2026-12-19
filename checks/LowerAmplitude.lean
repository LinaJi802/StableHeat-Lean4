import checks.GaussianResidual

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a L t : ℝ}

/-- The bracket whose negative power defines the heat subsolution. -/
def lowerBracket (a L t : ℝ) :=
  L^(1-a) + (a-1)*Form.Z^(a-1)*(t^((3-a)/2)/((3-a)/2))

def lowerAmplitude (a L t : ℝ) := (lowerBracket a L t)^(-p a)

lemma bracket_positive (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) (ht : 0 < t) :
    0 < lowerBracket a L t := by
  have h₁ : 0 < a-1 := sub_pos.mpr ha.1
  have h₂ : 0 < (3-a)/2 := by linarith [ha.2]
  have hz := Form.Z_pos
  unfold lowerBracket
  positivity

lemma lower_positive (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) (ht : 0 < t) :
    0 < lowerAmplitude a L t :=
  rpow_pos_of_pos (bracket_positive ha hL ht) _

lemma normal_power (a : ℝ) :
    Form.Z^(a-1) = (2*π)^((1-a)/2) := by
  have h : 0 < 2*π := by positivity
  rw [Form.Z,sqrt_eq_rpow,inv_rpow (by positivity),← rpow_mul h.le,← rpow_neg h.le]
  congr 1
  ring

/-- Lines 585–588. All powers are of positive real numbers. -/
lemma lower_identity (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) (ht : 0 < t) :
    lowerAmplitude a L t ^ (1-a) =
      L^(1-a)+2*(a-1)/(3-a)*(2*π)^((1-a)/2)*t^((3-a)/2) := by
  rw [lowerAmplitude, ← rpow_mul (bracket_positive ha hL ht).le,
    show -p a*(1-a)=1 by linarith only [p_mul ha.1],rpow_one,lowerBracket,normal_power,div_div_eq_mul_div]
  ring

lemma lower_le (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) (ht : 0 < t) :
    lowerAmplitude a L t ≤ L := by
  have hk : 0 < a-1 := sub_pos.mpr ha.1
  have hq : 0 < (3-a)/2 := by linarith [ha.2]
  have hz := Form.Z_pos
  have h : L^(1-a) ≤ lowerBracket a L t := le_add_of_nonneg_right (by positivity)
  have hn : -p a ≤ 0 := by linarith [one_lt_p ha]
  apply (rpow_le_rpow_of_nonpos (rpow_pos_of_pos hL _) h hn).trans_eq
  rw [← rpow_mul hL.le,show (1-a) * (-p a) = 1 by linarith only [p_mul ha.1],rpow_one]

end Details

end Manuscript

#print axioms Manuscript.Details.lower_identity
#print axioms Manuscript.Details.lower_positive
#print axioms Manuscript.Details.lower_le

