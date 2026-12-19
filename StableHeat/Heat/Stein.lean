import StableHeat.Heat.Principle
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Gaussian integration by parts for bounded C¹ functions. -/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open Form (m)

lemma gaussian_id : Integrable (fun x : ℝ => x) m :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

lemma gaussian_linear {f : ℝ → ℝ} (h : BB f) : Integrable (fun x => x*f x) m := by
  obtain ⟨C,hC⟩ := h.bound
  refine (gaussian_id.abs.mul_const C).mono' (measurable_id.mul h.meas).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

lemma stein {f g : ℝ → ℝ} (hf : BB f) (hg : BB g) (hd : ∀ x, HasDerivAt f (g x) x) :
    (∫ y, y * f y ∂m) = ∫ y, g y ∂m := by
  let dw x := -x*weight x
  have hi : Integrable (dw * f) := by
    have h := (Form.gaussian_integrable.mp (gaussian_linear hf)).neg
    apply h.congr
    filter_upwards with x
    simp only [Pi.neg_apply,Pi.mul_apply,dw]
    ring
  have h₁ : Integrable (weight * g) := Form.gaussian_integrable.mp hg.integrable
  have h₂ : Integrable (weight * f) := Form.gaussian_integrable.mp hf.integrable
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => weight_deriv x) (fun x _ => hd x) h₁ hi h₂
  rw [Form.gaussian_integral,Form.gaussian_integral,h,← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- Any scalar trajectory with bounded derivative on the interior is
absolutely continuous up to the endpoints, provided it is continuous there. -/
lemma ac_of_bounded_derivative {f g : ℝ → ℝ} {s t C : ℝ}
    (hst : s ≤ t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt f (g r) r)
    (hb : ∀ r ∈ Ioo s t, |g r| ≤ C) : AbsolutelyContinuousOnInterval f s t := by
  have hi : IntervalIntegrable g volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst]
    have hm : AEStronglyMeasurable g (volume.restrict (Ioo s t)) :=
      (measurable_deriv f).aestronglyMeasurable.congr (ae_restrict_of_forall_mem
        measurableSet_Ioo (fun r hr => (hd r hr).deriv))
    exact Integrable.of_bound hm C (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun r hr => by rw [Real.norm_eq_abs]; exact hb r hr))
  have hp := hi.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp)
  have h₀ : AbsolutelyContinuousOnInterval (fun _ => f s) s t :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  apply (hp.add h₀).congr
  rw [uIcc_of_le hst]
  intro r hr
  have e : (∫ x in s..r, g x) = f r - f s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hc.mono (Icc_subset_Icc_right hr.2))
      (fun x hx => hd x ⟨hx.1,hx.2.trans_le hr.2⟩)
      (hi.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hr.1 hr.2)))
  simp [e]

end StableHeat.Heat
