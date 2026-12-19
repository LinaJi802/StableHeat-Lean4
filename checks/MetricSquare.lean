import checks.LowerExponential

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Geometric
variable {x y u v ε : ℝ}
variable {B k d L A C z w : ℝ}

lemma two_sq (x y : ℝ) : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]

lemma metric_sq (hy : 0 ≤ y) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hb : y ≤ B) (hk : 0 ≤ k) (h₁ : Geometric.value x y ≤ 2*k)
    (h₂ : Geometric.value u v ≤ 2*k) :
    (Geometric.value u v - Geometric.value x y)^2 ≤
      2*(expFactor B k)^2 * expDistance x y u v := by
  have hh := bounded_pair hy hv hu hb hk h₁ h₂
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at hs
  have hi (u v : ℝ) : (|u|+|v|)^2 ≤ 2*(u^2+v^2) := by
    nlinarith only [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
  exact hs.trans ((mul_le_mul_of_nonneg_left (hi _ _) (sq_nonneg _)).trans_eq
    (by unfold expDistance; ring))

lemma root_distance (he : 0 < ε) (hx : ε ≤ x) (hu : 0 ≤ u) :
    ε * (√u-√x)^2 ≤ (u-x)^2 := by
  have hp : ε ≤ (√u+√x)^2 := by
    nlinarith only [hx,sq_sqrt (he.le.trans hx),sq_sqrt hu,hu,
      mul_nonneg (sqrt_nonneg u) (sqrt_nonneg x)]
  refine (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,← sq_sub_sq,sq_sqrt hu,sq_sqrt (he.le.trans hx)]

lemma cross_squared (he : 0 < ε) (hx : ε ≤ x) (hy : ε ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : x ≤ B) (h₂ : y ≤ B) :
    ε * (√y*√u - √x*√v)^2 ≤ 2*B*((u-x)^2 + (v-y)^2) := by
  have hq {x y u : ℝ} (hx : ε ≤ x) (hy : ε ≤ y) (hu : 0 ≤ u) (h : y ≤ B) :
      ε * (√y*(√u-√x))^2 ≤ B*(u-x)^2 := by
    rw [mul_pow,sq_sqrt (he.le.trans hy),mul_left_comm]
    exact mul_le_mul h (root_distance he hx hu) (by positivity) ((he.le.trans hy).trans h)
  have hs := add_le_add (hq hx hy hu h₂) (hq hy hx hv h₁)
  rw [show √y * √u - √x * √v = √y*(√u-√x)-√x*(√v-√y) by ring]
  refine (mul_le_mul_of_nonneg_left (two_sq _ _) he.le).trans ?_
  linarith only [hs]

lemma bounded_gap (he : 0 < ε) (hx : ε ≤ x) (hy : ε ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : x ≤ B) (h₂ : y ≤ B) :
    gap x y u v ≤ (B / ε^2) * ((u-x)^2 + (v-y)^2) := by
  have h := cross_squared he hx hy hu hv h₁ h₂
  have hp : ε ≤ √x*√y := by
    calc
      ε = √ε * √ε := (mul_self_sqrt he.le).symm
      _ ≤ _ := mul_le_mul (sqrt_le_sqrt hx) (sqrt_le_sqrt hy) (sqrt_nonneg _) (sqrt_nonneg _)
  have hB := he.trans_le (hx.trans h₁)
  rw [gap]
  refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < 2*ε)
    (show 2*ε ≤ 2*√x*√y by linarith only [hp])) ?_
  field_simp
  linarith only [h]

end Details

end Manuscript

#print axioms Manuscript.Details.metric_sq
#print axioms Manuscript.Details.root_distance
#print axioms Manuscript.Details.cross_squared
#print axioms Manuscript.Details.bounded_gap

