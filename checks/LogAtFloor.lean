import checks.LikelihoodIsometry

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {ε x y z : ℝ}

def floorLog (ε x : ℝ) := log (max ε x)
def floorSlope (ε x : ℝ) := 1 / max ε x

lemma floorLog_cont (he : 0 < ε) : Continuous (floorLog ε) :=
  (continuous_const.max continuous_id).log (fun x => (he.trans_le (le_max_left _ x)).ne')

lemma floorSlope_cont (he : 0 < ε) : Continuous (floorSlope ε) :=
  continuous_const.div (continuous_const.max continuous_id)
    (fun x => (he.trans_le (le_max_left _ x)).ne')

lemma clamp_tail (he : 0 < ε) (hx : 2*ε ≤ x) (y : ℝ) :
    |1/x * (max ε y - y)| ≤ 1/ε^2 * (y-x)^2 := by
  rcases le_total ε y with h|h
  · rw [max_eq_right h,sub_self,mul_zero,abs_zero]
    positivity
  have h₀ : 0 < x := by linarith
  rw [max_eq_left h,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h))]
  calc
    _ ≤ 1/ε * (x-y) := by gcongr <;> linarith
    _ = (ε*(x-y))/ε^2 := by field_simp
    _ ≤ ((x-y)*(x-y))/ε^2 := by gcongr <;> linarith
    _ = _ := by ring

lemma floor_taylor (he : 0 < ε) (hx : 2*ε ≤ x) (y : ℝ) :
    |floorLog ε y - floorLog ε x - floorSlope ε x * (y-x)| ≤ 3/ε^2 * (y-x)^2 ∧
      (floorLog ε y - floorLog ε x)^2 ≤ (2/ε)^2 * (y-x)^2 := by
  have hl : ε ≤ x := by linarith
  have hy := (half_le_self he.le).trans (le_max_left ε y)
  have hb : (max ε y-x)^2 ≤ (y-x)^2 := by
    rw [← sq_abs,← sq_abs (y-x)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rcases le_total ε y with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h,abs_of_nonpos (by linarith : ε-x ≤ 0),
      abs_of_nonpos (by linarith : y-x ≤ 0)]
    linarith
  unfold floorLog floorSlope
  rw [max_eq_right hl]
  constructor
  · have hu := (log_error he hl hy).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [show log (max ε y) - log x - 1/x*(y-x) =
        (log (max ε y) - log x - 1/x*(max ε y-x)) + 1/x*(max ε y-y) by ring]
    exact ((abs_add_le _ _).trans (add_le_add hu (clamp_tail he hx y))).trans_eq (by ring)
  exact (log_sq_bound he hl hy).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.floorLog_cont
#print axioms StableHeat.Growth.Sampling.Quadratic.floorSlope_cont
#print axioms StableHeat.Growth.Sampling.Quadratic.floor_taylor

