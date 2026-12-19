import checks.OscillatorEstimates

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

lemma ac_segment (hf : LocalAC f) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval f s t := by
  have h : 0 ≤ |s|+|t| := by positivity
  refine (hf _ h).mono ?_
  rw [uIcc_of_le hst,uIcc_of_le (by linarith only [h])]
  exact Icc_subset_Icc (by linarith [neg_abs_le s,abs_nonneg t])
    (by linarith [le_abs_self t,abs_nonneg s])

lemma ac_differences (hf : LocalAC f) (hd : ∀ᵐ t, HasDerivAt f (g t) t) (hg : Integrable g)
    (hst : s ≤ t) : f t - f s ≤ ∫ x, ‖g x‖ := by
  have he : (∫ x in s..t, g x) = f t - f s := by
    rw [← (ac_segment hf hst).integral_deriv_eq_sub]
    exact intervalIntegral.integral_congr_ae (hd.mono fun x hx _ => hx.deriv.symm)
  rw [← he]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
  rw [intervalIntegral.integral_of_le hst]
  exact setIntegral_le_integral hg.norm (ae_of_all _ fun _ => norm_nonneg _)

theorem ac_uniform (hf : LocalAC f) (hi : Integrable f) (hd : ∀ᵐ t, HasDerivAt f (g t) t)
    (hg : Integrable g) (t : ℝ) : f t ≤ ∫ x, ‖g x‖ := by
  by_contra! h
  let b := f t - ∫ x, ‖g x‖
  have hb : 0 < b := sub_pos.mpr h
  have hconst : IntegrableOn (fun _ => b) (Iic t) := by
    refine hi.norm.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_eq_abs,abs_of_pos hb,Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    exact sub_le_comm.mp (ac_differences hf hd hg (mem_Iic.mp hx))
  simpa [Real.volume_Iic,hb.ne'] using ((integrableOn_const_iff (by finiteness)).mp hconst)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.ac_segment
#print axioms Manuscript.Sobolev.ac_differences
#print axioms Manuscript.Sobolev.ac_uniform

