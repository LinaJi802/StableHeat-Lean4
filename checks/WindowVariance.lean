import checks.KilledDifference
import StableHeat.Density.VerySmall

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a h W v H : ℝ}

def waitTime (h W : ℝ) := 8*h*W
def variance (h W : ℝ) := waitTime h W - h + 2*h*W

theorem interval_geometry (hh : 0 < h) (hW : 1 ≤ W) :
    let t := waitTime h W
    let H := t+h
    let v := variance h W
    h ≤ t ∧ 0 < H ∧ H ≤ 9*W*h ∧ 2*h*W ≤ v ∧ v ≤ 5*H/4 := by
  have hle := le_mul_of_one_le_right hh.le hW
  simp only [variance,waitTime]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma variance_sqrt (hh : 0 < h) (hW : 0 < W) :
    √(2*h*W)/Form.Z = √(4*π*h*W) := by
  rw [Form.Z,div_inv_eq_mul,← sqrt_mul (by positivity)]
  congr 1
  ring

lemma gaussian_identity (hh : 0 < h) (hW : 0 < W) (v w : ℝ) :
    √(4*π*h*W)*K v w = (2*h*W/v)^(1/2:ℝ)*exp (-(w^2)/(2*v)) := by
  rw [← variance_sqrt hh hW,K,← mul_assoc,div_mul_div_cancel₀ Form.Z_pos.ne',
    ← sqrt_eq_rpow,sqrt_div (by positivity)]

theorem envelope_two_fifths (hh : 0 < h) (hW : 0 < W)
    (hH : 0 < H) (h₁ : 2*h*W ≤ v) (h₂ : v ≤ 5*H/4) (w : ℝ) :
    (2*h*W/v)^(1/2:ℝ)*exp (-(w^2)/(2*v)) ≤ exp (-(2*w^2)/(5*H)) := by
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h₁
  refine (mul_le_of_le_one_left (exp_pos _).le
    (rpow_le_one (by positivity) ((div_le_one hv).mpr h₁) (by norm_num))).trans
      (exp_le_exp.mpr ?_)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg w)]

def wideConst (a : ℝ) := heatCap a * 9^p a

theorem window_power (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hW : 0 < W) (hH : 0 < H) (he : H ≤ 9*W*h) :
    heatCap a*h^(-p a) ≤ wideConst a*W^p a * H^(-p a) := by
  have hg := heatCap_pos ha
  have hp := (zero_lt_one.trans (one_lt_p ha)).le
  have hv := rpow_le_rpow hH.le he hp
  rw [mul_rpow (by positivity) hh.le,mul_rpow (by norm_num) hW.le] at hv
  rw [wideConst,rpow_neg hH.le,rpow_neg hh.le]
  field_simp
  linarith only [hv]

end Details

end Manuscript

#print axioms Manuscript.Details.interval_geometry
#print axioms Manuscript.Details.variance_sqrt
#print axioms Manuscript.Details.gaussian_identity
#print axioms Manuscript.Details.envelope_two_fifths
#print axioms Manuscript.Details.window_power

