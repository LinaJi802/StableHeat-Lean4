import checks.LastLogUnit
import checks.LinearPerturbation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

open Details (perturbation errorRate decayRate)
open StableHeat.Shooting

theorem log_error (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) :
    ∃ C > 0, ∀ u ≥ c, ∀ l x : ℝ,
      perturbation a (u*exp (l*γ a)) x ∈ Icc 0 (C * exp (-errorRate a*l)) := by
  obtain ⟨B,hB,h⟩ := Projection.point_gap ha (d:=0) (by norm_num)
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

lemma scaled_error (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) (x) :
    W a (x/√t) / t - Linear.kill a L t x =
      perturbation a (L*t^γ a) (x/√t) / t := by
  have hm := mul_nonneg hL (rpow_nonneg ht.le (γ a))
  have he := (point_mild ha hm).nn _ zero_lt_one (x/√t)
  rw [Linear.kill,point_scaling ha hL ht,factor_power ha.1 ht he,W,perturbation]
  ring

theorem potential_bound (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) :
    ∃ B > (0:ℝ), ∀ L ≥ c, ∀ t > 0, ∀ x,
      W a (x/√t) / t - Linear.kill a L t x ≤ B*t^(-errorRate a-1) := by
  obtain ⟨B,hB,h⟩ := log_error ha hc
  refine ⟨B,hB,fun L hL t ht x => ?_⟩
  have hh := (h _ hL (log t) (x/√t)).2
  rw [mul_comm (-errorRate _),exp_mul,exp_mul,exp_log ht] at hh
  rw [scaled_error ha (hc.le.trans hL) ht,rpow_sub ht,rpow_one,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh ht.le

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.log_error
#print axioms Manuscript.LinearEstimate.scaled_error
#print axioms Manuscript.LinearEstimate.potential_bound

