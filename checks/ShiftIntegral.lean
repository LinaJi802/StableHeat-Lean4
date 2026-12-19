import checks.MassShift

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

lemma shift_zero (hz : 0 < z) : shifted 0 z = z := by
  rw [shifted,sub_zero,max_eq_left hz.le]

lemma density_integral (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d)
    (hm : Measurable f) (h₀ : f 0 = 0) (hn : ∀ r, 0 ≤ f r) :
    (∫⁻ z, ENNReal.ofReal (f (shifted d z)) ∂nu a) =
      ∫⁻ r, ENNReal.ofReal (f r * kernelDensity a d r) ∂positives := by
  rw [shifted_image ha hd hm.ennreal_ofReal (by simp [h₀])]
  exact lintegral_congr fun r => by rw [ENNReal.ofReal_mul (hn _),mul_comm]

lemma density_change (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d)
    (hm : Measurable f) (h₀ : f 0 = 0) (hn : ∀ r, 0 ≤ f r)
    (hi : Integrable (fun z => f (shifted d z)) (nu a)) :
    Integrable (fun r => f r * kernelDensity a d r) positives ∧
    (∫ r, f r * kernelDensity a d r ∂positives) = ∫ z, f (shifted d z) ∂nu a := by
  have hw : 0 ≤ᵐ[positives] (fun r => f r * kernelDensity a d r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (hn _) (kernelDensity_nn ha hd hr)
  have hZ := ae_of_all (nu a) fun z => hn (shifted d z)
  have he := density_integral ha hd hm h₀ hn
  have ht := (hasFiniteIntegral_iff_ofReal hZ).mp hi.2
  rw [he] at ht
  have hu : Integrable (fun r => f r * kernelDensity a d r) positives :=
    ⟨(show Measurable _ from hm.mul (by unfold kernelDensity; fun_prop)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hw).mpr ht⟩
  refine ⟨hu,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hw hu.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hZ hi.aestronglyMeasurable,he]

end Details

end Manuscript

#print axioms Manuscript.Details.shift_zero
#print axioms Manuscript.Details.density_integral
#print axioms Manuscript.Details.density_change

