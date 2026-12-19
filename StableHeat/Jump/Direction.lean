import StableHeat.Jump.Euclidean

/-! The scalar remainder retains its sign dependence. Projection on
the normal and on the orthogonal unit vector gives both estimates
without any third derivative bound. -/
noncomputable section
namespace StableHeat.Jump
open Real Set
variable {x b e z : ℝ}

def reach (x b z : ℝ) := b + if 0 < x*z then |x| else 0
lemma reach_ge (x b z) : b ≤ reach x b z := by
  unfold reach; split <;> simp [abs_nonneg]
lemma reach_pos (x) (hb : 0 < b) (z) : 0 < reach x b z := hb.trans_le (reach_ge _ _ _)
lemma reach_le (x b z) : reach x b z ≤ 2*N x b := by
  have h := abs_N₁ x b
  have h' := (le_abs_self b).trans (abs_N₂ x b)
  unfold reach; split <;> linarith [abs_nonneg x]
lemma cost_nn (hb : 0 ≤ b) (he : 0 ≤ e) : 0 ≤ cost b e :=
  le_min (div_nonneg (sq_nonneg _) hb) he

lemma vertical (x) (hb : 0 < b) (he : 0 ≤ e) :
    slack x b x (b+e) ≤ 2*cost b e := by
  have hl := slack_linear x b 0 e
  have hq := slack_quadratic x b 0 e
  simp only [add_zero,abs_zero,zero_add,abs_of_nonneg he,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow] at hl hq
  rw [cost,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),le_min_iff]
  refine ⟨?_,hl⟩
  rw [← mul_div_assoc,le_div_iff₀ hb]
  have hs := slack_nn x b x (b+e)
  linarith only [hq,sq_nonneg e,
    mul_le_mul_of_nonneg_right ((le_abs_self b).trans (abs_N₂ x b)) hs,mul_nonneg hb.le hs]

lemma radial_linear (hb : 0 < b) (he : 0 ≤ x*e) :
    slack x b (x+e) b ≤ ny x b ^ 2 * |e| := by
  have h : N (x+e) b ≤ N x b + |e| := by simpa [N,sqrt_sq_eq_abs] using N_add x b e 0
  have hp : 0 ≤ nx x b * e := by rw [nx,div_mul_eq_mul_div]; exact div_nonneg he (N_nn _ _)
  have he' : nx x b * e = |nx x b| * |e| := by rw [← abs_mul,abs_of_nonneg hp]
  have hl : nx x b ^ 2 ≤ |nx x b| := by
    rw [← sq_abs,pow_two]; exact mul_le_of_le_one_right (abs_nonneg _) (nx_le _ _)
  have hj := slack_inc x b e 0
  simp only [add_zero,proj,mul_zero] at hj
  rw [hj,he']
  linarith only [h,mul_le_mul_of_nonneg_right hl (abs_nonneg e),
    congrArg (· * |e|) (normal x hb)]

lemma radial_quadratic (hb : 0 < b) (he : 0 ≤ x*e) :
    N x b * slack x b (x+e) b ≤ ny x b ^ 2 * e^2 := by
  have hn : 0 ≤ nx x b * e := by rw [nx,div_mul_eq_mul_div]; exact div_nonneg he (N_nn _ _)
  have hp : N x b ≤ proj x b (x+e) b := by
    have h' := proj_self x b
    unfold proj at *
    linarith
  have h : ny x b * (x+e) - nx x b*b = ny x b*e := by
    rw [ny,nx]; ring
  have h₀ := orthogonal x (x+e) b hb
  rw [h,mul_pow,sq_sub_sq] at h₀
  refine (mul_le_mul_of_nonneg_right
    (hp.trans (le_add_of_nonneg_left (N_nn (x+e) b))) (slack_nn x b (x+e) b)).trans_eq ?_
  exact h₀

lemma normal_ratio (x z) (hb : 0 < b) :
    ny x b ^ 2 ≤ 4 * (b / reach x b z)^2 := by
  have hn := N_pos x hb
  have hk := reach_pos x hb z
  have he : ny x b ≤ 2*(b/reach x b z) := by
    rw [ny,← mul_div_assoc,div_le_div_iff₀ hn hk]
    linarith only [mul_le_mul_of_nonneg_left (reach_le x b z) hb.le]
  refine (pow_le_pow_left₀ (ny_nn x hb.le) he 2).trans_eq ?_
  ring

theorem one_sided (x z e) (hb : 0 < b) (he : 0 < x*z → 0 ≤ x*e) :
    slack x b (x+e) b ≤ 8*(b/reach x b z)^2 * cost (reach x b z) |e| := by
  let k := reach x b z
  have hk : 0 < k := reach_pos x hb z
  have hs := slack_nn x b (x+e) b
  have hl : slack x b (x+e) b ≤ 8*(b/k)^2 * |e| ∧
      k * slack x b (x+e) b ≤ 8*(b/k)^2 * |e|^2 := by
    by_cases hz : 0 < x*z
    · have hr : ny x b ^ 2 ≤ 4*(b/k)^2 := normal_ratio _ _ hb
      have h1 := (radial_linear hb (he hz)).trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
      have h2 := (radial_quadratic hb (he hz)).trans (mul_le_mul_of_nonneg_right hr (sq_nonneg e))
      have h3 := mul_le_mul_of_nonneg_right (show k ≤ 2*N x b from reach_le _ _ _) hs
      rw [sq_abs]
      constructor <;> linarith only [h1,h2,h3,hs]
    · rw [show k = b by simp [k,reach,hz],div_self hb.ne',sq_abs]
      have h1 := slack_linear x b e 0
      have h2 := slack_quadratic x b e 0
      simp only [add_zero,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h1 h2
      constructor <;> linarith only [h1,h2,abs_nonneg e,sq_nonneg e,mul_nonneg hb.le hs,
        mul_le_mul_of_nonneg_right ((le_abs_self b).trans (abs_N₂ x b)) hs]
  rw [cost,mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ hl.1
  rw [← mul_div_assoc,le_div_iff₀ hk,mul_comm]
  exact hl.2

end StableHeat.Jump
