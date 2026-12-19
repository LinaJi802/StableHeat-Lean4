import checks.RemainderIntegral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat

variable {a c H t : ℝ}

def perturbation (a u x : ℝ) :=
  a * (StableHeat.F a x^(a-1) - pointV a u 1 x^(a-1))

/-- In lines 757–760 the initial scaled strength is at least c.
Keep the specified rate instead of just a positive decay rate. -/
theorem linear_error (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) :
    ∃ C > 0, ∀ u ≥ c, ∀ l x : ℝ,
      perturbation a (u*exp (l*γ a)) x ∈ Icc 0 (C * exp (-errorRate a*l)) := by
  obtain ⟨B,hB,h⟩ := point_deficit ha (d:=0) (by norm_num)
  let k := q a (Lambda a)
  have hk : 0 < k := (rates ha).2.2.1
  have hp := zero_lt_one.trans ha.1
  have hm := sub_pos.mpr ha.1
  refine ⟨a*(B*c^(-k))^(a-1),by positivity,?_⟩
  intro u hu l x
  have hh := hc.trans_le hu
  have hh' := mul_pos hh (exp_pos (l*γ a))
  obtain ⟨hn,he⟩ := h _ hh' x
  have hz := (point_mild ha hh'.le).nn _ zero_lt_one x
  have hd : StableHeat.F a x - pointV a (u*exp (l*γ a)) 1 x ≤
      B*c^(-k)*exp (-decayRate a*l) := by
    rw [neg_zero,zero_mul,exp_zero,mul_one,mul_rpow hh.le (exp_pos _).le,← exp_mul,
      show l*γ a*(-q a (Lambda a)) = -decayRate a*l by
        unfold decayRate
        linear_combination -l*gamma_q (l:=Lambda a) ha,← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hc hu (neg_nonpos.mpr hk.le)) hB.le)
        (exp_pos _).le)
  have hs := sub_nonneg.mp hn
  refine ⟨mul_nonneg hp.le (sub_nonneg.mpr (rpow_le_rpow hz hs hm.le)),?_⟩
  have he' := (diff_power ha hz hs).trans (rpow_le_rpow hn hd hm.le)
  rw [mul_rpow (by positivity) (exp_pos _).le,← exp_mul,
    show -decayRate a*l*(a-1) = -errorRate a*l by unfold errorRate; ring] at he'
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he' hp.le

theorem linear_error_original (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) :
    ∃ C > 0, ∀ H > 0, ∀ L : ℝ, c ≤ L*H^γ a → ∀ t > 0, ∀ x : ℝ,
      perturbation a (L*t^γ a) x ≤ C*exp (-errorRate a*log (t/H)) := by
  obtain ⟨C,hC,h⟩ := linear_error ha hc
  refine ⟨C,hC,?_⟩
  intro H hH L hL t ht x
  have he := (h _ hL (log (t/H)) x).2
  rw [exp_mul,exp_log (div_pos ht hH),div_rpow ht.le hH.le,
    mul_assoc,mul_div_cancel₀ _ (rpow_pos_of_pos hH _).ne'] at he
  exact he

end Details

end Manuscript

#print axioms Manuscript.Details.linear_error
#print axioms Manuscript.Details.linear_error_original

