import checks.GroundMinimum

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Geometric
variable {a : ℝ}

lemma gaussian_tail_integral {g : ℝ → ℝ} {C d z : ℝ}
    (hd : 0 < d) (hc : 0 < C) (hi : Integrable g volume) (hz : 0 ≤ z)
    (hg : ∀ x, g x ≤ C*exp (-d*x^2)) :
    (∫ y in Ioi z, g y) ≤ (C*√(π/d))*exp (-d*z^2) := by
  have hn := (hi.indicator (s := Ioi z) measurableSet_Ioi).comp_add_left z
  have hk := (integrable_exp_neg_mul_sq hd).const_mul (C*exp (-d*z^2))
  rw [← integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ z]
  refine (integral_mono hn hk ?_).trans_eq ?_
  · intro t
    dsimp only
    by_cases h : z+t ∈ Ioi z
    · rw [indicator_of_mem h,mul_assoc,←exp_add]
      refine (hg _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hc.le)
      have ht : 0 < t := by change z < z+t at h; linarith
      linarith only [mul_nonneg (mul_pos hd ht).le hz]
    rw [indicator_of_notMem h]
    positivity
  · rw [integral_const_mul,integral_gaussian]
    ring

theorem flux_abs (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) :
    |flux E x| ≤ fluxBound a * ∫ y in Ioi |x|, G E y := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (flux_derivative ha E |x|).continuousAt.continuousWithinAt
    (fun y (_ : y ∈ Ioi |x|) => flux_derivative ha E y)
    (fluxD_integrable ha E).integrableOn (flux_limit ha E)
  have h : |flux E x| = |flux E (|x|)| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx,flux_odd E,abs_neg]
  rw [h, ← abs_neg (flux E |x|),← zero_sub,← he,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono
    (fluxD_integrable ha E).abs.integrableOn
    ((density_integrable E).const_mul _).integrableOn (fluxD_bound ha E))

theorem flux_gaussian (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) :
    ∃ C > 0, ∀ x,
      fluxBound a * (∫ y in Ioi |x|, G E y) ≤ C * exp (-(3/8)*x^2) := by
  obtain ⟨B,hB,h⟩ := G_gaussian E (d := 3/8) (by norm_num) (by norm_num)
  have hb := fluxBound_pos ha
  refine ⟨fluxBound a * (B * √(π/(3/8))),by positivity,fun x => ?_⟩
  rw [mul_assoc]
  have hd := gaussian_tail_integral (by norm_num) hB (density_integrable E) (abs_nonneg x) h
  rw [sq_abs] at hd
  exact mul_le_mul_of_nonneg_left hd hb.le

end Details

end Manuscript

#print axioms Manuscript.Details.gaussian_tail_integral
#print axioms Manuscript.Details.flux_abs
#print axioms Manuscript.Details.flux_gaussian

