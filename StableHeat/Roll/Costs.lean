import StableHeat.Roll.Scalar

/-! A scalar bound on the net loss, including removal above the mass threshold. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {n A j i m : ℝ}

lemma chip_loss (hx : 0 < x) (hy : 0 < y) (hn : 0 ≤ n) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hi : k + 1/50 * j ≤ i) (h : r ≤ x → y ≤ exp (59/50*n)*x ∨ j ≤ k) (A) :
    chip (7/8) 1 r x y (level n) A * (k+drag (level n) A*j) ≤
      2*exp (n/3)*(y*k) + 52*exp (-n/200)*(chip (1/2) 2 r x y (level n) A*i) := by
  let v := chip (1/2) 2 r x y (level n) A
  let u := chip (7/8) 1 r x y (level n) A
  have hv : 0 ≤ v := chip_nn _ _ _ hx.le hy.le _ _
  have hu : 0 ≤ u := chip_nn _ _ _ hx.le hy.le _ _
  have hi' : 0 ≤ i := by linarith
  have he : u ≤ exp (n/3)*y + exp (-n/200)*v :=
    (chip_split hx hy n r A).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hv))
  have hf := mul_le_mul_of_nonneg_right he hk
  have h₁ := mul_le_mul_of_nonneg_left hi (mul_nonneg (exp_pos (-n/200)).le hv)
  have h₂ := mul_nonneg (mul_nonneg (exp_pos (-n/200)).le hv) hj
  have h₃ := mul_nonneg (mul_nonneg (exp_pos (-n/200)).le hv) hk
  have h₄ := mul_nonneg (mul_nonneg (exp_pos (n/3)).le hy.le) hk
  change u * _ ≤ _ + _ * (v*i)
  by_cases h' : r ≤ x
  · rcases h h' with hg|hg
    · have hm : u*drag (level n) A ≤ exp (-n/200)*v := chip_drag hx hy hn hg r A
      linarith only [hf,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hm hj]
    · have hm := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left hj (drag_mem (level n) A).2).trans hg) hu
      linarith only [hf,h₁,h₂,h₃,hm]
  · simp only [u,v,chip,retain,ite_eq_right h',zero_mul,mul_zero,add_zero]
    positivity

lemma chip_effort (hx : 0 < x) (hy : 0 < y) (hn : 0 < n) (hj : 0 ≤ j) (hi : j/n ≤ i) (r A) :
    chip (7/8) 1 r x y (level n) A * j ≤ exp 1*n*(chip (7/8) (1-1/n) r x y (level n) A*i) := by
  refine (mul_le_mul_of_nonneg_right (chip_relax hx hy hn r A) hj).trans ?_
  have he := (div_le_iff₀ hn).mp hi
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (exp_pos 1).le
    (chip_nn (7/8) (1-1/n) r hx.le hy.le (level n) A))]

end StableHeat.Growth
