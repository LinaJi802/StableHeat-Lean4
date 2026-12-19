import checks.GaussianUpper

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.Heat

variable {a d C : ℝ}

/-- The residual and initial comparison required of the upper barrier. -/
theorem point_supersolution (ha : a ∈ Ioo (1:ℝ) 2) (hd : d ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C₀ > 0, ∀ C ≥ C₀,
      (∀ t > 0, ∀ x, 0 ≤ parabolic (upperTrial a d C) t x + upperTrial a d C t x ^ a) ∧
      ∀ L ≥ 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, L*K t x ≤ upperTrial a d C t x := by
  obtain ⟨C₀,h₀,h⟩ := upper_constant ha.1 hd
  refine ⟨C₀,h₀,?_⟩
  intro C hC
  have hp := h₀.trans_le hC
  constructor
  · intro t ht x
    have hj := h C hC (x^2/t) (by positivity)
    rw [← mul_div_assoc,← mul_div_assoc,← upper_residual ha.1 ht hp] at hj
    exact nonneg_of_mul_nonneg_left
      ((le_div_iff₀ (upper_pos ht hp a d x)).mp hj |>.trans' (zero_mul _).ge) ht
  intro L hL
  have hg := gamma_pos ha
  have hc : Continuous (fun t : ℝ => L*Form.Z*t^γ a) :=
    continuous_const.mul (continuous_id'.rpow_const (fun _ => .inr hg.le))
  have ht : Tendsto (fun t : ℝ => L*Form.Z*t^γ a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow hg.ne',mul_zero] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds hp),self_mem_nhdsWithin] with t htc ht
  change 0 < t at ht
  change L * Form.Z * t^γ a < C at htc
  intro x
  have hpow : L * (Form.Z / √t) ≤ C*t^(-p a) := by
    rw [rpow_neg ht.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos ht _)]
    rw [γ,rpow_sub ht,← sqrt_eq_rpow] at htc
    exact le_trans (le_of_eq (by ring)) htc.le
  rw [upperTrial_formula ht, K,← mul_assoc]
  exact mul_le_mul hpow (exp_le_exp.mpr (by
    rw [show -(x^2)/(2*t) = (-(1/2))*x^2/t by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hd.2.le) (sq_nonneg _)) ht.le))
    (exp_pos _).le (by positivity)

end Details

end Manuscript

#print axioms Manuscript.Details.point_supersolution

