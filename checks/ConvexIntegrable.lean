import checks.SecondRepresentative

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

lemma ac_difference (hf : LocalAC f) (hd : ∀ᵐ t, HasDerivAt f (g t) t) (hst : s ≤ t) :
    f t - f s = ∫ x in s..t, g x := by
  rw [← (ac_segment hf hst).integral_deriv_eq_sub]
  exact intervalIntegral.integral_congr_ae (hd.mono fun x hx _ => hx.deriv)

lemma positive_slope (hf : LocalAC f) (hd : ∀ᵐ t, HasDerivAt f (g t) t)
    (hm : Monotone g) (hs : 0 ≤ g s) (hst : s ≤ t) : f s ≤ f t := by
  rw [← sub_nonneg,ac_difference hf hd hst]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hst
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hs.trans (hm hx.1)

lemma negative_slope (hf : LocalAC f) (hd : ∀ᵐ t, HasDerivAt f (g t) t)
    (hm : Monotone g) (ht : g t ≤ 0) (hst : s ≤ t) : f t ≤ f s := by
  rw [← sub_nonpos,ac_difference hf hd hst,intervalIntegral.integral_of_le hst]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (hm hx.2).trans ht

theorem integrable_convex_zero (hf : LocalAC f) (hi : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (hd : ∀ᵐ t, HasDerivAt f (g t) t) (hm : Monotone g) (t : ℝ) : f t = 0 := by
  by_contra ht
  have hc (S : Set ℝ) (hS : MeasurableSet S) (hu : ∀ x ∈ S, f t ≤ f x) :
      IntegrableOn (fun _ => f t) S := by
    refine hi.norm.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hn t),abs_of_nonneg (hn x)]
    exact hu x hx
  rcases le_total 0 (g t) with h|h
  · have h' := hc (Ici t) measurableSet_Ici (fun _ he => positive_slope hf hd hm h he)
    simpa [Real.volume_Ici,ht] using ((integrableOn_const_iff (by finiteness)).mp h')
  have h' := hc (Iic t) measurableSet_Iic (fun _ he => negative_slope hf hd hm h he)
  simpa [Real.volume_Iic,ht] using ((integrableOn_const_iff (by finiteness)).mp h')

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.ac_difference
#print axioms Manuscript.Sobolev.positive_slope
#print axioms Manuscript.Sobolev.negative_slope
#print axioms Manuscript.Sobolev.integrable_convex_zero

