import checks.SmallTestPair

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
open Shooting
variable {j k : ℝ → ℝ} {m : ℝ} {U V : SpaceTime}

lemma rate_change (H : Input a m f) (J : Local a R L h g)
    (ht : 0 < t) (x) :
    rateAt a m (fun y => f y+g y) t x - rateAt a m f t x ∈
      Icc 0 (a*L^(a-1)/h) := by
  have hh := H.rates_add J.hg (δ := 0) le_rfl ht x
  simp only [θrate,add_zero,slope_self] at hh
  refine ⟨sub_nonneg.mpr hh.1,hh.2.trans ?_⟩
  have hb := rpow_le_rpow (P_nonneg J.hg.nn t x) (J.warm t x) (sub_nonneg.mpr H.ha.1.le)
  rw [mul_comm L,factor_power H.ha.1 J.hh J.hL] at hb
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (zero_lt_one.trans H.ha.1).le

namespace Model
variable (M : Model a)

lemma rate_late (he : 0 < ε) (hh : ε ≤ h) (hf : Data f) (J : Local a R L h g)
    (ht : 0 < t) (x) :
    rateAt a (pulse a ε) (fun y => f y+g y) t x - rateAt a (pulse a ε) f t x ≤
      M.lateC R * L^(a-1) * (h/t)^θ a / t := by
  have H : Input a (pulse a ε) f := ⟨M.ha,(pulse_pos _ he).le,hf⟩
  have hb := (H.add_bounds J.hg ht x).1
  have hu := M.response he hh le_rfl hf J ht x
  have h₁ := slope_cost M.ha (H.nn ht x) (H.nn ht x) hb hb hu hu
  rw [slope_self,slope_self] at h₁
  refine h₁.trans (le_of_eq ?_)
  have hC := M.response_pos J.hR
  have hL := J.hL
  have hp := J.hh
  have hρ : -(Lambda a+1/2)*(a-1) = -θ a - 1 := by
    unfold θ ρ; linear_combination -p_mul M.ha.1
  rw [amp,mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),
    mul_rpow hC.le hL,← rpow_mul hp.le,← rpow_mul ht.le,hρ,
    show ρ a (Lambda a)*(a-1) = θ a by unfold θ; ring,rpow_sub ht,rpow_one,rpow_neg ht.le,
    div_rpow hp.le ht.le,lateC]
  ring

lemma rate_cost (he : 0 < ε) (hh : ε ≤ h) (hf : Data f) (J : Local a R L h g)
    (hs : 0 < s) (hst : s ≤ t) :
    Cost s t (rateAt a (pulse a ε) f) (rateAt a (pulse a ε) (fun y => f y+g y))
      (M.lateFee R * L^(a-1)*(h/s)^θ a) := by
  have hL := J.hL
  have hc := M.late_pos J.hR
  rw [lateFee,div_mul_eq_mul_div]
  exact tail_cost hs hst (by positivity) (theta_range M.ha).1 J.hh
    (fun r hr => M.rate_late he hh hf J (hs.trans_le hr.1))

end Model

end StableHeat.Mix

#print axioms StableHeat.Mix.rate_change
#print axioms StableHeat.Mix.Model.rate_late
#print axioms StableHeat.Mix.Model.rate_cost

