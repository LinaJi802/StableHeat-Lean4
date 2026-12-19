import checks.LogRebate

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {x y j k w b δ : ℝ}

/-- Actual change of the Laplace-gap numerator and the lower transform.
Here r is the density multiplying the original compensator. -/
structure Update (x y j k w r : ℝ) : Prop where
  nn : 0 ≤ w
  pos : 0 < r
  first : x+j = x*r
  second : (y+k)*(1+w) = y*r

namespace Update
variable (h : Update x y j k w r)
include h

lemma cross : x*(y+k)*w = y*j - x*k := by
  linear_combination x*h.second - y*h.first

lemma relative (hx : 0 < x) (hy : 0 < y) (hk : 0 < y+k) :
    log (x+j) - log (y+k) - (log x - log y) = log (1+w) := by
  have hn := h.nn
  have hr := h.pos
  have hv := congrArg Real.log h.second
  rw [Real.log_mul hk.ne' (by positivity),Real.log_mul hy.ne' hr.ne'] at hv
  rw [h.first,Real.log_mul hx.ne' hr.ne']
  linarith only [hv]

lemma units (hx : 0 < x) (hy : 0 < y) :
    j/x - k/y = r * (w/(1+w)) := by
  have hn := h.nn
  have he : y+k = y*r/(1+w) := (eq_div_iff (by positivity)).mpr h.second
  rw [show j = x*r-x by linarith only [h.first],show k = y*r/(1+w)-y by linarith only [he]]
  field_simp
  ring

lemma controlled (hd : 0 < δ) (hx : x ∈ Icc δ 1) (hy : y ∈ Icc δ 1)
    (hk : δ ≤ y+k) :
    correction w ≤ (2 / (δ*δ)^2) * (j^2 + k^2) := by
  have hn := h.nn
  have h₁ : δ*δ*w ≤ |j|+|k| := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hx.1 hk hd.le (hd.le.trans hx.1)) hn).trans ?_
    rw [h.cross]
    refine (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add ?_ ?_))
    · rw [abs_mul,abs_of_nonneg (hd.le.trans hy.1)]
      exact mul_le_of_le_one_left (abs_nonneg _) hy.2
    rw [abs_mul,abs_of_nonneg (hd.le.trans hx.1)]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2
  refine (correction_le hn).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans ?_
  nlinarith only [sq_nonneg (|j|-|k|),sq_abs j,sq_abs k]

end Update

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Update.relative
#print axioms StableHeat.Growth.Sampling.Quadratic.Update.units
#print axioms StableHeat.Growth.Sampling.Quadratic.Update.controlled

