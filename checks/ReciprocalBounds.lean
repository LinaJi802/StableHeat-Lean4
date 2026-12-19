import checks.ExtendedStop

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {ε x y z : ℝ}

lemma inverse_error (he : 0 < ε) (hx : ε ≤ x) (hz : ε ≤ z) :
    |1/z - 1/x + 1/x^2*(z-x)| ≤ 1/ε^3*(z-x)^2 ∧
      (1/z - 1/x)^2 ≤ 1/ε^4*(z-x)^2 := by
  have h := he.trans_le hx
  have k := he.trans_le hz
  have ha : ε^3 ≤ z*x^2 := by
    rw [show ε^3 = ε*ε^2 by ring]
    gcongr
  have hb : ε^4 ≤ z^2*x^2 := by
    rw [show ε^4 = ε^2*ε^2 by ring]
    gcongr
  constructor
  · rw [show 1/z-1/x+1/x^2*(z-x) = 1/(z*x^2)*(z-x)^2 by field_simp; ring,
      abs_of_nonneg (by positivity)]
    gcongr
  rw [show (1/z-1/x)^2 = 1/(z^2*x^2)*(z-x)^2 by field_simp; ring]
  gcongr

def invSlope (x : ℝ) := -(1/x^2)
def floorInv (ε x : ℝ) := 1 / max ε x
def invAt (ε x : ℝ) := invSlope (max ε x)

lemma inverse_taylor (he : 0 < ε) (hx : 2*ε ≤ x) (y : ℝ) :
    |floorInv ε y - floorInv ε x - invAt ε x * (y-x)| ≤ 2/ε^3*(y-x)^2 ∧
    (floorInv ε y - floorInv ε x)^2 ≤ 1/ε^4*(y-x)^2 := by
  have hl : ε ≤ x := by linarith
  have hp := he.trans_le hl
  have ha := inverse_error he hl (le_max_left ε y)
  have hb : (max ε y-x)^2 ≤ (y-x)^2 := by
    rw [← sq_abs,← sq_abs (y-x)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rcases le_total ε y with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h,abs_of_nonpos (by linarith : ε-x ≤ 0),
      abs_of_nonpos (by linarith : y-x ≤ 0)]
    linarith
  unfold floorInv invAt invSlope
  rw [max_eq_right hl]
  constructor
  · have hu := ha.1.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    have hv := mul_le_mul (one_div_le_one_div_of_le he hl) (clamp_tail he hx y)
      (abs_nonneg _) (by positivity)
    rw [show 1/max ε y - 1/x - -(1/x^2)*(y-x) =
        (1/max ε y - 1/x + 1/x^2*(max ε y-x)) - 1/x*(1/x*(max ε y-y)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/x)]
    exact (add_le_add hu hv).trans_eq (by ring)
  exact ha.2.trans (mul_le_mul_of_nonneg_left hb (by positivity))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.inverse_error
#print axioms StableHeat.Growth.Sampling.Quadratic.inverse_taylor

