import checks.RatioTaylor

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {x y x' y' δ : ℝ}

lemma relative_error (hd : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) (hx' : |x'-x| ≤ 1)
    (hy' : |y'-y| ≤ 1) (hu : |u| ≤ 2*|log δ|)
    (he : u = log x'-log y'-(log x-log y)) :
    |u-1/x*(x'-x)-(-1/y)*(y'-y)| ≤ errCap δ*((x'-x)^2+(y'-y)^2) ∧
    u^2 ≤ sqCap δ*((x'-x)^2+(y'-y)^2) := by
  by_cases hb : δ/2 ≤ x' ∧ δ/2 ≤ y'
  · have hs : 0 ≤ (x'-x)^2+(y'-y)^2 := by positivity
    have ht : u = (log x'-log x) - (log y'-log y) := by rw [he]; ring
    constructor
    · have hf : u-1/x*(x'-x)-(-1/y)*(y'-y) =
          (log x'-log x-1/x*(x'-x))-(log y'-log y-1/y*(y'-y)) := by rw [ht]; ring
      rw [hf]
      refine (abs_sub _ _).trans ((add_le_add (log_error hd hx hb.1)
        (log_error hd hy hb.2)).trans ?_)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
      rw [ht]
      nlinarith only [log_sq_bound hd hx hb.1,log_sq_bound hd hy hb.2,
        sq_nonneg ((log x'-log x)+(log y'-log y))]
  exact cap_large hd hx hy hx' hy' hu hb

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.relative_error

