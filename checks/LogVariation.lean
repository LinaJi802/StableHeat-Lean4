import checks.ClippedSlope

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {x y x' y' δ : ℝ}

lemma log_sandwich (hx : 0 < x) (hy : 0 < y) :
    log y - log x ∈ Icc ((y-x)/y) ((y-x)/x) := by
  rw [sub_div,sub_div,div_self hx.ne',div_self hy.ne']
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h₁
  rw [Real.log_div hy.ne' hx.ne'] at h₂
  constructor <;> linarith

lemma log_error (hd : 0 < δ) (hx : δ ≤ x) (hy : δ/2 ≤ y) :
    |log y - log x - (1/x)*(y-x)| ≤ 2/δ^2*(y-x)^2 := by
  have hu := hd.trans_le hx
  have hv := lt_of_lt_of_le (half_pos hd) hy
  have hh := log_sandwich hu hv
  rw [one_div,inv_mul_eq_div,abs_of_nonpos (sub_nonpos.mpr hh.2)]
  calc
    _ ≤ (y-x)/x - (y-x)/y := by linarith [hh.1]
    _ = (y-x)^2/(x*y) := by field_simp
    _ ≤ (y-x)^2/(δ*(δ/2)) := by
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul hx hy (by positivity) hu.le)
    _ = _ := by field_simp

lemma log_sq_bound (hd : 0 < δ) (hx : δ ≤ x) (hy : δ/2 ≤ y) :
    (log y-log x)^2 ≤ (2/δ)^2*(y-x)^2 := by
  have hu := hd.trans_le hx
  have hv := lt_of_lt_of_le (half_pos hd) hy
  have hh := log_sandwich hu hv
  rw [← mul_pow,← sq_abs,← sq_abs (2/δ*(y-x)),abs_mul,abs_of_pos (show 0 < 2/δ by positivity)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have h : ∀ r : ℝ, δ/2 ≤ r → |(y-x)/r| ≤ 2/δ*|y-x| := by
    intro r hr
    rw [abs_div,abs_of_pos ((half_pos hd).trans_le hr)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hd) hr).trans_eq
      (by field_simp)
  exact abs_le.mpr ⟨(neg_le_neg (h y hy)).trans ((neg_abs_le _).trans hh.1),
    hh.2.trans ((le_abs_self _).trans (h x ((half_le_self hd.le).trans hx)))⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.log_sandwich
#print axioms StableHeat.Growth.Sampling.Quadratic.log_error
#print axioms StableHeat.Growth.Sampling.Quadratic.log_sq_bound

