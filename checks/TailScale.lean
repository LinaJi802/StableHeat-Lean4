import checks.DiffusionWall

/-! Rescale the exterior estimate at a time proportional to log b.
All constants are independent of b. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma loss_sq (x R : ℝ) : (5/6)*x^2-5*R^2 ≤ (max (|x|-R) 0)^2 := by
  rcases le_total (|x|-R) 0 with h|h
  · rw [max_eq_right h]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (show |x| ≤ R by linarith) 2
    rw [sq_abs] at hh
    linarith [sq_nonneg R]
  rw [max_eq_left h]
  nlinarith only [sq_nonneg (|x|-6*R),sq_abs x]

lemma log_cap (hp : 0 < r) (hb : 0 < b) (hl : 1 ≤ log b) (hk : 0 ≤ k) :
    (1+k*log b)^r/b ≤ ((1+k)*r)^r := by
  have hx := (add_one_le_exp (log b/r))
  have h : 1+k*log b ≤ ((1+k)*r)*exp (log b/r) := by
    have hh : log b ≤ r*exp (log b/r) := by
      rw [← div_le_iff₀' hp];linarith
    rw [mul_assoc]
    exact (show 1+k*log b ≤ (1+k)*log b by linarith).trans
      (mul_le_mul_of_nonneg_left hh (by positivity))
  have hu : 0 < log b := zero_lt_one.trans_le hl
  rw [div_le_iff₀ hb]
  apply (rpow_le_rpow (by positivity) h hp.le).trans_eq
  rw [mul_rpow (by positivity) (exp_pos _).le,← exp_mul,div_mul_cancel₀ _ hp.ne',exp_log hb]

lemma width_loss (hd : 0 < d) (hl : 1 ≤ log b) (x : ℝ)
    (ht : t = (3*(d+2))*log b) :
    -(3/8)*(max (|√(1+t)*x|-edge d b) 0)^2/t ≤ 5/2 - (5/16)*x^2 := by
  have hv : 0 < log b := zero_lt_one.trans_le hl
  have hu : 0 < t := by rw [ht];positivity
  have h₁ := loss_sq (√(1+t)*x) (edge d b)
  rw [mul_pow,sq_sqrt (by positivity),edge_eq hd hl] at h₁
  rw [div_le_iff₀ hu]
  have h₂ : 4*(d+2)*log b = 4*t/3 := by rw [ht];ring
  rw [h₂] at h₁
  linarith only [h₁,sq_nonneg x]

lemma tail_loss (hd : 0 < d) (hl : 1 ≤ log b) (x : ℝ)
    (ht : t = (3*(d+2))*log b) :
    -((√(1+t)*x)^2)/(2*(t+(d+2))) ≤ -(5/16)*x^2 := by
  have hv : 0 < log b := zero_lt_one.trans_le hl
  have hu : 0 < t := by rw [ht];positivity
  have hw : 3*(d+2) ≤ t :=
    (le_mul_of_one_le_right (by positivity) hl).trans_eq ht.symm
  rw [mul_pow,sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg x),mul_nonneg hd.le (sq_nonneg x),
    sq_nonneg x]

lemma amp_loss (ht : 1 ≤ t) (hr : 0 < r) :
    (1+t)^r * t^(-r) ≤ 2^r := by
  have hu := zero_lt_one.trans_le ht
  rw [rpow_neg hu.le,← div_eq_mul_inv,← div_rpow (by positivity) hu.le]
  exact rpow_le_rpow (by positivity) ((div_le_iff₀ hu).mpr (by linarith)) hr.le

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.log_cap
#print axioms StableHeat.Growth.Sampling.width_loss
#print axioms StableHeat.Growth.Sampling.tail_loss
#print axioms StableHeat.Growth.Sampling.amp_loss
