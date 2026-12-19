import checks.CountEnergy

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

/-- The finite-variation part when log R is written in terms of
log(1-exp(-D)). The maximum fixes the value away from the support. -/
def correction (w : ℝ) := max 0 (log (1+8/9*w) - (8/9)*log (1+w))

lemma correction_nn (w : ℝ) : 0 ≤ correction w := le_max_left _ _

lemma correction_eq (hw : 0 ≤ u) :
    correction u = log (1+8/9*u) - (8/9)*log (1+u) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+u ∈ Ioi (0:ℝ) from show 0 < 1+u by positivity)
    (show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ)<1))
    (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,log_one,mul_zero,add_zero,
    show 8/9*(1+u)+1/9*1 = 1+8/9*u by ring] at h
  exact max_eq_right (sub_nonneg.mpr h)

lemma correction_le (hw : 0 ≤ u) : correction u ≤ u^2 := by
  rw [correction_eq hw]
  have hh := Real.log_le_sub_one_of_pos (show 0 < 1+8/9*u by positivity)
  have hl : u-u^2 ≤ log (1+u) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hw)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg hw 3]
  linarith only [hh,hl,sq_nonneg u]

lemma correction_jump (hw : 0 ≤ u) :
    -(1/9)*log (1+u) + correction u = log (Sampling.factor (8/9) u) := by
  rw [correction_eq hw,Sampling.factor,Real.log_div (by positivity) (by positivity)]
  ring

lemma correction_meas : Measurable correction := by
  unfold correction
  fun_prop

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.correction_eq
#print axioms StableHeat.Growth.Sampling.Quadratic.correction_le
#print axioms StableHeat.Growth.Sampling.Quadratic.correction_jump

