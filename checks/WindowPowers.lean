import checks.WindowSupremum

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a h W H s τ : ℝ}

lemma width_power_eq (a h W : ℝ) :
    h^ρ a (Lambda a)*W^(p a+ρ a (Lambda a)) =
      h^ρ a (Lambda a)*W^(Lambda a+1/2) := by
  rw [show p a+ρ a (Lambda a) = Lambda a+1/2 by unfold ρ; ring]

lemma window_late (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hW : 1 ≤ W)
    (hτ : 0 < τ) (hs : τ ≤ s) (hH : H = waitTime h W + h) :
    W^p a * H^ρ a (Lambda a) * (s+h)^(-Lambda a-1/2) ≤
      (9^ρ a (Lambda a)*τ^(-Lambda a-1/2)) *
      (h^ρ a (Lambda a)*W^(p a+ρ a (Lambda a))) := by
  have hw := zero_lt_one.trans_le hW
  have hΛ := (gamma_pos ha).trans (Lambda_bounds ha).1
  obtain ⟨_,h₁,h₂,_⟩ := interval_geometry hh hW
  subst H
  have hc := rpow_le_rpow h₁.le h₂ (rates ha).1.le
  rw [mul_rpow (by positivity) hh.le,mul_rpow (by norm_num) hw.le] at hc
  have he := rpow_le_rpow_of_nonpos hτ (hs.trans (le_add_of_nonneg_right hh.le))
    (by linarith : -Lambda a-1/2 ≤ 0)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hc (rpow_nonneg hw.le (p a))) he
    (rpow_nonneg (by linarith) _) (by positivity)).trans_eq
  rw [rpow_add hw]
  ring

lemma window_early (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hW : 1 ≤ W)
    (hτ : 0 < τ) (ht : τ ≤ waitTime h W) :
    1 ≤ (8/τ)^ρ a (Lambda a)*(h*W)^ρ a (Lambda a) ∧
    (8/τ)^ρ a (Lambda a)*(h*W)^ρ a (Lambda a) ≤
      (8/τ)^ρ a (Lambda a)*(h^ρ a (Lambda a)*W^(Lambda a+1/2)) := by
  have hw := zero_lt_one.trans_le hW
  constructor
  · rw [← mul_rpow (by positivity) (by positivity)]
    refine one_le_rpow ?_ (rates ha).1.le
    rw [div_mul_eq_mul_div,one_le_div hτ]
    unfold waitTime at ht
    linarith
  · rw [mul_rpow hh.le hw.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hW (by unfold ρ; linarith [one_lt_p ha]))
      (rpow_nonneg hh.le _)) (by positivity)

end Details

end Manuscript

#print axioms Manuscript.Details.width_power_eq
#print axioms Manuscript.Details.window_late
#print axioms Manuscript.Details.window_early

