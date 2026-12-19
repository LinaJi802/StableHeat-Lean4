import checks.MetricSquare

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

def slopeCap (ε B : ℝ) := √B / (2*√ε)
def quadCap (ε B k : ℝ) := ((B+ε)/ε^2) * (2 * (expFactor B k)^2)

lemma slope_le (he : 0 < ε) (hx : ε ≤ x) (hy : y ≤ B) :
    Geometric.slope x y ≤ slopeCap ε B :=
  (div_le_div_of_nonneg_right (sqrt_le_sqrt hy) (by positivity)).trans
    (div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx) (by norm_num)))

lemma upper_gap (he : 0 < ε) (hx : ε ≤ x) (hy : ε ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : x ≤ B) (h₂ : y ≤ B) :
    gap x y u v ≤ slopeCap ε B * (u+v) := by
  rw [gap_eq (he.trans_le hx) (he.trans_le hy) hu hv,mul_add]
  exact (sub_le_self _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).trans
    (add_le_add (mul_le_mul_of_nonneg_right (slope_le he hx h₂) hu)
      (mul_le_mul_of_nonneg_right (slope_le he hy h₁) hv))

lemma cap_nonneg (he : 0 < ε) (hb : 0 ≤ B) (k : ℝ) : 0 ≤ quadCap ε B k := by
  unfold quadCap
  positivity

lemma cutoff_gap (he : 0 < ε) (hx : ε ≤ x) (hy : ε ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : x ≤ B+ε) (h₂ : y ≤ B+ε) (hd : 0 ≤ d)
    (h : u+v ≤ 2*k → (u-x)^2+(v-y)^2 ≤ 2*(expFactor B k)^2*d) :
    gap x y u v ≤ quadCap ε B k * d +
      2*slopeCap ε (B+ε) * max (u+v-k) 0 := by
  have hc : 0 ≤ slopeCap ε (B+ε) := by unfold slopeCap; positivity
  have hb : 0 ≤ B := by linarith only [hx,h₁]
  rcases le_or_gt (u+v) (2*k) with h'|h'
  · refine (bounded_gap he hx hy hu hv h₁ h₂).trans ?_
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (le_max_right _ _))
    rw [quadCap,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h h') (by positivity)
  refine (upper_gap he hx hy hu hv h₁ h₂).trans ?_
  refine le_add_of_nonneg_of_le (mul_nonneg (cap_nonneg he hb _) hd) ?_
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h',le_max_left (u+v-k) 0]) hc

end Details

end Manuscript

#print axioms Manuscript.Details.upper_gap
#print axioms Manuscript.Details.cap_nonneg
#print axioms Manuscript.Details.cutoff_gap

