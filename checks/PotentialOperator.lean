import checks.TwoProfiles

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a : ℝ}

/-- Lines 702–706. -/
def profileOperator (a : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  (1/2) * (deriv (deriv v) x + x*deriv v x) +
    (2-a)/(2*(a-1)) * ((deriv v x)^2 / v x) + v x - (a-1)/a * (v x)^2

lemma potential_derivative (P : StableHeat.Profile a) (x : ℝ) :
    HasDerivAt P.W (P.slopeLogW x * P.W x) x := by
  apply ((P.dw x).const_mul a).congr_deriv
  unfold StableHeat.Profile.slopeLogW StableHeat.Profile.W StableHeat.Profile.U
  ring

lemma potential_second (P : StableHeat.Profile a) (x : ℝ) :
    deriv (deriv P.W) x = (deriv P.slopeLogW x + P.slopeLogW x ^ 2)*P.W x := by
  have e : deriv P.W = P.slopeLogW * P.W := funext fun y => (potential_derivative P y).deriv
  rw [e, ((P.dslopeLogW x).mul (potential_derivative P x)).deriv, (P.dslopeLogW x).deriv]
  ring

lemma normalized_operator {b : ℝ} (P : StableHeat.Profile b) (a x : ℝ) :
    profileOperator a P.W x / P.W x =
      (1/2)*(deriv P.slopeLogW x+P.slopeLogW x^2+x*P.slopeLogW x) +
      (2-a)/(2*(a-1)) * P.slopeLogW x^2 + 1 - (a-1)/a * P.W x := by
  have hp := P.W_pos x
  unfold profileOperator
  rw [potential_second, (potential_derivative P x).deriv]
  field_simp

theorem stationary_operator (P : StableHeat.Profile a) (x : ℝ) :
    profileOperator a P.W x = 0 := by
  have h := normalized_operator P a x
  rw [(P.dslopeLogW x).deriv] at h
  have hp := P.W_pos x
  apply (div_eq_zero_iff.mp _).resolve_right hp.ne'
  rw [h]
  have hm := sub_pos.mpr P.range_a.1
  have ha := zero_lt_one.trans P.range_a.1
  field_simp
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.profileOperator
#print axioms Manuscript.Details.normalized_operator
#print axioms Manuscript.Details.stationary_operator

