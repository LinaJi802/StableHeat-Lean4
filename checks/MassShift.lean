import StableHeat.Statement.CutExponent

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

def shifted (d z : ℝ) := max (z-d) 0
def kernelDensity (a d r : ℝ) := cAlpha a * (r+d)^(-1-a)
abbrev positives := volume.restrict (Ioi (0:ℝ))

theorem image_integral (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : 0 ≤ u)
    {F : ℝ → ℝ≥0∞} (hm : Measurable F) (hF : F 0 = 0) :
    (∫⁻ z, F (Cut.J a d u z) ∂nu a) = ENNReal.ofReal (cAlpha a*u) *
      ∫⁻ r in Ioi (0:ℝ), F r * ENNReal.ofReal ((r+d)^(-1-a)) := by
  rw [Cut.image_law (zero_lt_one.trans ha.1) hd hu hm hF,
    ENNReal.ofReal_mul (c_pos ha).le,mul_comm (ENNReal.ofReal (cAlpha a)),mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal (cAlpha a)) _ ENNReal.ofReal_ne_top]
  refine congrArg (ENNReal.ofReal u * ·) (lintegral_congr fun r => ?_)
  rw [ENNReal.ofReal_mul (c_pos ha).le,mul_assoc,mul_comm (F r)]

lemma shifted_image (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d)
    {F : ℝ → ℝ≥0∞} (hm : Measurable F) (hF : F 0 = 0) :
    (∫⁻ z, F (shifted d z) ∂nu a) =
      ∫⁻ r, ENNReal.ofReal (kernelDensity a d r) * F r ∂positives := by
  rcases hd.eq_or_lt with rfl|hp
  · have he : (fun z => F (shifted 0 z)) =ᵐ[nu a] F := by
      filter_upwards [Levy.ae_pos a] with z hz
      simp [shifted,max_eq_left hz.le]
    rw [lintegral_congr_ae he,nu,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
    simp only [kernelDensity,add_zero,positives]
    rfl
  · have h := Cut.image_law (zero_lt_one.trans ha.1) hp zero_le_one hm hF
    simp only [Cut.J,SPDE.Dynkin.root,one_rpow,one_mul,ENNReal.ofReal_one] at h
    exact h

lemma shifted_le (hd : 0 ≤ d) (hz : 0 ≤ z) : shifted d z ≤ z :=
  max_le (sub_le_self _ hd) hz

lemma kernelDensity_nn (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d) (hr : 0 < r) :
    0 ≤ kernelDensity a d r :=
  mul_nonneg (c_pos ha).le (rpow_nonneg (add_nonneg hr.le hd) _)

lemma kernelDensity_le (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d) (hr : 0 < r) :
    kernelDensity a d r ≤ kernelDensity a 0 r := by
  unfold kernelDensity
  rw [add_zero]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr
    (le_add_of_nonneg_right hd) (by linarith [ha.1])) (c_pos ha).le

end Details

end Manuscript

#print axioms Manuscript.Details.image_integral
#print axioms Manuscript.Details.shifted_image
#print axioms Manuscript.Details.shifted_le
#print axioms Manuscript.Details.kernelDensity_nn
#print axioms Manuscript.Details.kernelDensity_le

