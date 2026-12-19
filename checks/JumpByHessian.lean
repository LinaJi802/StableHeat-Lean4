import checks.QuadraticJump
import StableHeat.Physical.Cost

/-! Integrate the Hessian bound on the line segment and combine it
with the global linear estimate for large jumps. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set
variable (q : Tune) {A b j e : ℝ}

theorem rem_cost_hessian (x) (hA : 0 ≤ A) (hb : 0 < b) (hw : b ≤ q.σ A) (he : |e| ≤ j) :
    |q.rem x A (x+e) (A+j)| ≤ 5*Jump.cost b j := by
  have hp : 0 < A := hA.lt_of_ne (by rintro rfl; simp at hw; exact hb.not_ge hw)
  have hj := (abs_nonneg _).trans he
  have hq := Manuscript.Details.jump_quadratic q x hp he
  rw [abs_of_nonneg (q.rem_nn _ _ hA (add_nonneg hA hj)),Jump.cost,
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 5)]
  refine le_min (hq.trans ?_) (by linarith only [q.rem_linear x e hA hj,he])
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div₀ (by nlinarith only [sq_nonneg j]) (by nlinarith only [sq_nonneg j]) hb hw

end StableHeat.Jump.Tune

#print axioms StableHeat.Jump.Tune.rem_cost_hessian

