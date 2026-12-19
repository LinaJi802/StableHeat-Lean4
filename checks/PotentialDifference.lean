import checks.PotentialOperator

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a b : ℝ}

/-- Difference of the two nonlinear operators on any positive argument. -/
theorem operator_delta (v : ℝ → ℝ) (ha : 1 < a) (hab : a < b) (x : ℝ) (hx : 0 < v x) :
    profileOperator a v x - profileOperator b v x =
        (b-a)/(2*(a-1)*(b-1)) * ((deriv v x)^2/v x) +
        (b-a)/(a*b)*(v x)^2 ∧
    0 < profileOperator a v x - profileOperator b v x := by
  have hb := ha.trans hab
  have hp := zero_lt_one.trans ha
  have hq := zero_lt_one.trans hb
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have h₃ := sub_pos.mpr hab
  have e : profileOperator a v x - profileOperator b v x =
      (b-a)/(2*(a-1)*(b-1)) * ((deriv v x)^2/v x) + (b-a)/(a*b)*(v x)^2 := by
    unfold profileOperator
    field_simp
    ring
  exact ⟨e,by rw [e]; positivity⟩

/-- Lines 709–714 with the special choice v = W_b. -/
theorem operator_positive (P : StableHeat.Profile b) (ha : 1 < a) (hab : a < b) (x : ℝ) :
    profileOperator a P.W x =
        (b-a)/(2*(a-1)*(b-1)) * ((deriv P.W x)^2/P.W x) +
        (b-a)/(a*b)*(P.W x)^2 ∧
    0 < profileOperator a P.W x := by
  simpa only [stationary_operator P,sub_zero] using operator_delta P.W ha hab x (P.W_pos x)

/-- A global maximum of the log ratio is a contact point. -/
lemma log_contact (P : StableHeat.Profile a) (Q : StableHeat.Profile b) (x : ℝ)
    (h : ∀ y, log (Q.W y) - log (P.W y) ≤ log (Q.W x) - log (P.W x)) :
    Q.slopeLogW x = P.slopeLogW x ∧ deriv Q.slopeLogW x ≤ deriv P.slopeLogW x := by
  have hf (y) := (Q.dlogW y).sub (P.dlogW y)
  obtain ⟨h₁,h₂⟩ := second_deriv_nonpos h hf ((Q.dslopeLogW x).sub (P.dslopeLogW x))
  rw [(Q.dslopeLogW x).deriv, (P.dslopeLogW x).deriv]
  exact ⟨sub_eq_zero.mp h₁,sub_nonpos.mp h₂⟩

/-- Line 719. The first two inequalities hold at any ratio maximum.
The last inequality would follow if that maximum were at least one. -/
theorem operator_at_max (P : StableHeat.Profile a) (Q : StableHeat.Profile b)
    (hab : a < b) (x : ℝ)
    (h : ∀ y, log (Q.W y) - log (P.W y) ≤ log (Q.W x) - log (P.W x)) :
    let D := profileOperator a Q.W x / Q.W x - profileOperator a P.W x / P.W x
    0 < D ∧ D ≤ -(a-1)/a*(Q.W x-P.W x) ∧
      (P.W x ≤ Q.W x → -(a-1)/a*(Q.W x-P.W x) ≤ 0) := by
  have ha := P.range_a.1
  obtain ⟨he,hle⟩ := log_contact P Q x h
  refine ⟨?_,?_,?_⟩
  · rw [stationary_operator P,zero_div,sub_zero]
    exact div_pos (operator_positive Q ha hab x).2 (Q.W_pos x)
  · rw [normalized_operator,normalized_operator,he,neg_div]
    linarith only [hle]
  · intro hw
    rw [neg_div]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_pos (sub_pos.mpr ha) (zero_lt_one.trans ha)).le)
      (sub_nonneg.mpr hw)

end Details

end Manuscript

#print axioms Manuscript.Details.operator_delta
#print axioms Manuscript.Details.operator_positive
#print axioms Manuscript.Details.operator_at_max

