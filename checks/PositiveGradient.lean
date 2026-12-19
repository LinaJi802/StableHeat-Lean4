import checks.UniformEvolution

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
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

lemma quadratic_upper (hf : Differentiable ℝ f) (hg : Differentiable ℝ (deriv f))
    (hB : 0 ≤ B) (hb : ∀ z, |deriv (deriv f) z| ≤ B) (x y) :
    f y ≤ f x + deriv f x * (y-x) + B*(y-x)^2 := by
  obtain ⟨z,hz,he⟩ := Details.space_mean hf x y
  obtain ⟨w,_,hw⟩ := Details.space_mean hg x z
  have hh : |z-x| ≤ |y-x| := by
    rcases le_total x y with hm|hm
    · rw [min_eq_left hm,max_eq_right hm] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr hm)]
      linarith [hz.2]
    rw [min_eq_right hm,max_eq_left hm] at hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr hm)]
    linarith [hz.1]
  have ht : (deriv f z-deriv f x)*(y-x) ≤ B*(y-x)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,hw,abs_mul,← sq_abs (y-x),sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hb w) hh (abs_nonneg _) hB) (abs_nonneg _)
  linarith only [he,ht]

theorem first_by_value (hf : Differentiable ℝ f) (hg : Differentiable ℝ (deriv f))
    (hB : 0 ≤ B) (hb : ∀ z, |deriv (deriv f) z| ≤ B) (hp : ∀ x, 0 < f x) (x) :
    |deriv f x| ≤ (1+B)*√(f x) := by
  have hq (d) := (hp (x+d)).le.trans (quadratic_upper hf hg hB hb x (x+d))
  simp only [add_sub_cancel_left] at hq
  apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos (hp x))
  rw [mul_assoc,mul_self_sqrt (hp x).le,← abs_of_nonneg (sqrt_nonneg (f x)),← abs_mul]
  have h := sq_sqrt (hp x).le
  have h₁ := hq (√(f x))
  have h₂ := hq (-√(f x))
  rw [neg_sq,h] at h₂
  rw [h] at h₁
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.quadratic_upper
#print axioms Manuscript.LinearEstimate.first_by_value

