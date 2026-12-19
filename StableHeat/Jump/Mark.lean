import StableHeat.Jump.Cost

/-! The two sources of error in the vertical coordinate, and the
integrated estimate at one spatial location. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set Filter Topology MeasureTheory SPDE
variable (q : Tune) {a A j e z x : ℝ}

def error (a A : ℝ) :=
  q.slope A ^ a * q.σ A ^ (1-a) + q.slope A * (q.B+A)^(1-a)
def multiplier (a x A z : ℝ) := factor a (q.σ A) (reach x (q.σ A) z)
def localRem (x A e j l : ℝ) := q.rem x A (x+e*l) (A+j*l)

lemma error_nn (a) (hA : 0 ≤ A) : 0 ≤ q.error a A :=
  add_nonneg (mul_nonneg (rpow_nonneg (q.slope_pos hA).le _) (rpow_nonneg (q.σ_nn hA) _))
    (mul_nonneg (q.slope_pos hA).le (rpow_nonneg (q.den hA).le _))

lemma multiplier_nn (a x z) (hA : 0 ≤ A) : 0 ≤ q.multiplier a x A z :=
  factor_nn _ _ ((q.σ_nn hA).trans (reach_ge _ _ _))

lemma up_budget (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A) (hj : 0 ≤ j) :
    Budget (nu a) (fun l => 2*cost (q.σ A) (2*(q.slope A*(j*l))) +
      q.slope A*cost (q.B+A) (j*l)) (128*(j^a*q.error a A)) := by
  have hp := q.slope_pos hA.le
  have h₁ := (double_budget ha (q.σ_pos hA) (mul_nonneg hp.le hj)).scale
    (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := (cost_budget ha (q.den hA.le) hj).scale hp.le
  refine ((h₁.add h₂).transfer (ae_of_all _ fun l => by simp only [mul_assoc])).bigger ?_
  rw [error,mul_rpow hp.le hj]
  have ht := mul_nonneg (mul_nonneg (rpow_nonneg hj a) hp.le) (rpow_nonneg (q.den hA.le).le (1-a))
  linarith only [ht]

lemma mark_budget (ha : a ∈ Ioo (1:ℝ) 2) (x z e) (hA : 0 < A) (hj : 0 ≤ j)
    (he : 0 < x*z → 0 ≤ x*e) :
    Budget (nu a) (q.localRem x A e j)
      (512*(|e|^a*q.multiplier a x A z) + 128*(j^a*q.error a A)) := by
  have h₁ := directional_budget ha (reach_pos x (q.σ_pos hA) z) (q.σ A) e
  apply (h₁.add (q.up_budget ha hA hj)).mono
  · unfold localRem rem grad φ N nx ny σ slope
    fun_prop
  · filter_upwards [Levy.ae_pos a] with l hl
    exact q.rem_nn _ _ hA.le (add_nonneg hA.le (mul_nonneg hj hl.le))
  · filter_upwards [Levy.ae_pos a] with l hl
    have hu : 0 < x*z → 0 ≤ x*(e*l) := by
      intro h; rw [← mul_assoc]; exact mul_nonneg (he h) hl.le
    exact (q.jump_upper x z _ hA (mul_nonneg hj hl.le) hu).trans_eq (add_assoc _ _ _)

lemma error_bound (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A) :
    q.error a A ≤ 2*q.slope A * A^(1-a) := by
  have hp := q.slope_pos hA.le
  have h₁ := rpow_le_rpow_of_nonpos (mul_pos hp hA) (q.slope_σ hA.le) (sub_nonpos.mpr ha.1.le)
  have h₂ := rpow_le_rpow_of_nonpos hA (le_add_of_nonneg_left q.B_pos.le) (sub_nonpos.mpr ha.1.le)
  rw [error,two_mul,add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hp.le a)).trans_eq ?_)
    (mul_le_mul_of_nonneg_left h₂ hp.le)
  rw [mul_rpow hp.le hA.le,← mul_assoc,← rpow_add hp,add_sub_cancel,rpow_one]

end StableHeat.Jump.Tune
