import StableHeat.Jump.Width

/-! The regularized absolute value. Its supporting-plane remainder is a
sum of two nonnegative terms. The chosen linear functional is a support
also at zero mass. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set
variable (q : Tune) {A w j : ℝ}

def φ (x A : ℝ) := N x (q.σ A) - q.σ A
def grad (x A e j : ℝ) := nx x (q.σ A)*e + (ny x (q.σ A)-1)*q.slope A*j
def rem (x A y w : ℝ) := q.φ y w - q.φ x A - q.grad x A (y-x) (w-A)

@[simp] lemma φ_zero (A) (hA : 0 ≤ A) : q.φ 0 A = 0 := by
  simp [φ,N,sqrt_sq_eq_abs,abs_of_nonneg (q.σ_nn hA)]
lemma φ_nn (x A) : 0 ≤ q.φ x A :=
  sub_nonneg.mpr ((le_abs_self _).trans (abs_N₂ _ _))
lemma φ_le (x) (hA : 0 ≤ A) : q.φ x A ≤ |x| := by
  have he := N_le x (q.σ A)
  rw [abs_of_nonneg (q.σ_nn hA)] at he
  exact sub_le_iff_le_add.mpr he
lemma abs_le_φ (x) (hA : 0 ≤ A) : |x| ≤ q.φ x A + q.δ := by
  rw [φ]; linarith only [abs_N₁ x (q.σ A),q.σ_le hA]

lemma lip (x y) (hA : 0 ≤ A) (hw : 0 ≤ w) :
    |q.φ y w - q.φ x A| ≤ |y-x| + 2*|w-A| := by
  rw [φ,φ,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [N_sub y (q.σ w) x (q.σ A),N_le (y-x) (q.σ w-q.σ A),q.width_lip hA hw]

lemma grad_le (x e j) (hA : 0 ≤ A) : |q.grad x A e j| ≤ |e|+|j| := by
  unfold grad
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (nx_le _ _)
  · rw [abs_mul,abs_mul,abs_of_pos (q.slope_pos hA)]
    apply mul_le_of_le_one_left (abs_nonneg _)
    refine (mul_le_of_le_one_left (q.slope_pos hA).le ?_).trans (q.slope_le hA)
    have h := ny_nn x (q.σ_nn hA)
    have k := (le_abs_self _).trans (ny_le x (q.σ A))
    rw [abs_of_nonpos (sub_nonpos.mpr k)]; linarith

@[simp] lemma rem_zero (x A) : q.rem x A x A = 0 := by simp [rem,grad]

lemma rem_eq (x A y w) :
    q.rem x A y w = slack x (q.σ A) y (q.σ w) +
      (1-ny x (q.σ A))*(q.σ A+q.slope A*(w-A)-q.σ w) := by
  have h := proj_self x (q.σ A)
  unfold rem φ grad slack proj at *
  linarith only [h]

lemma bregman (x y) (hA : 0 ≤ A) (hw : 0 ≤ w) :
    slack x (q.σ A) y (q.σ w) ≤ q.rem x A y w := by
  rw [rem_eq]
  exact le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr ((le_abs_self _).trans (ny_le _ _))) (q.tangent_nonneg hA hw))

lemma rem_nn (x y) (hA : 0 ≤ A) (hw : 0 ≤ w) : 0 ≤ q.rem x A y w :=
  (slack_nn _ _ _ _).trans (q.bregman x y hA hw)

lemma rem_linear (x e) (hA : 0 ≤ A) (hj : 0 ≤ j) :
    q.rem x A (x+e) (A+j) ≤ 2*|e| + 3*j := by
  have hh := q.lip x (x+e) hA (add_nonneg hA hj)
  have hg := q.grad_le x e j hA
  simp only [add_sub_cancel_left,abs_of_nonneg hj] at hh hg
  rw [rem,add_sub_cancel_left,add_sub_cancel_left]
  linarith only [(abs_le.mp hh).2,(abs_le.mp hg).1]

lemma tangent_upper (x e) (hA : 0 ≤ A) (hj : 0 ≤ j) :
    q.rem x A (x+e) (A+j) ≤ slack x (q.σ A) (x+e) (q.σ A+q.slope A*j)
      + q.slope A*cost (q.B+A) j := by
  have he := q.tangent_nonneg hA (add_nonneg hA hj)
  rw [add_sub_cancel_left] at he
  have hs := pow_le_pow_left₀ (q.σ_nn (add_nonneg hA hj)) (sub_nonneg.mp he) 2
  have hn := sqrt_le_sqrt (add_le_add (le_refl ((x+e)^2)) hs)
  change N (x+e) (q.σ (A+j)) ≤ N (x+e) (q.σ A+q.slope A*j) at hn
  rw [rem,add_sub_cancel_left,add_sub_cancel_left,φ,φ,grad,slack_inc,proj]
  linarith only [hn,q.tangent_jump hA hj]

theorem jump_upper (x z e) (hA : 0 < A) (hj : 0 ≤ j) (he : 0 < x*z → 0 ≤ x*e) :
    q.rem x A (x+e) (A+j) ≤
      8*(q.σ A/reach x (q.σ A) z)^2 * cost (reach x (q.σ A) z) |2*e| +
      2*cost (q.σ A) (2*(q.slope A*j)) + q.slope A*cost (q.B+A) j := by
  refine (q.tangent_upper x e hA.le hj).trans (add_le_add ?_ le_rfl)
  have hs := q.σ_pos hA
  have h₂ := vertical x hs (by have := q.slope_pos hA.le; positivity : 0 ≤ 2*(q.slope A*j))
  have h₁ := one_sided x z (2*e) hs (fun h => by linarith only [he h])
  have h₃ := midpoint x (q.σ A) e (q.slope A*j)
  linarith only [h₁,h₂,h₃,slack_nn x (q.σ A) (x+e) (q.σ A+q.slope A*j)]

end StableHeat.Jump.Tune
