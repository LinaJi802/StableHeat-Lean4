import checks.LongCompactFloor
import StableHeat.Motion.Step
import StableHeat.Secant.Fields

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open Form Shooting Mix
open scoped BoundedContinuousFunction
variable {a s t T x y z C D R c b ε : ℝ} {u v V : SpaceTime}
  {Q : Frame a} {F G : ℝ →ᵇ ℝ} {g : ℝ → ℝ}

theorem ground_short (Q : Frame a) (hs : 0 < s) (ht : s ≤ T)
    (hu : Killed s T (Mix.potential a) u) (he : u s = incoming a s 1)
    (hC : T/s ≤ C) (z) : exp (-(StableHeat.W a 0 * C)) ≤ gauged a u T z := by
  have hp := hs.trans_le ht
  have hw : ∀ r ∈ Icc s T, ∀ y, Mix.potential a r y ≤ StableHeat.W a 0 / s :=
    fun _ hr _ => (div_le_div_of_nonneg_left (Q.W_pos _).le hs hr.1).trans
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (Q.W_bd.bound _)) hs.le)
  have hf : Data (incoming a s 1) := by
    refine ⟨incoming_bb hs _ _, fun y => ?_⟩
    simpa [incoming] using (mul_pos (rpow_pos_of_pos hs (-Lambda a)) (K_pos hs y)).le
  have h₀ : incoming a s 1 = fun y => s^(-Lambda a) * K s y := by ext; simp [incoming]
  have h := heat_floor hu hs ht (Q.rate hs _) hw hf data_zero
    (by intro y; rw [he]; simp [Mix.zero]) (√T*z)
  rw [h₀,P_scale,Free.kernel.advance hs ht,P_const,sub_zero] at h
  have h₁ : StableHeat.W a 0/s*(T-s) ≤ StableHeat.W a 0 * C := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
      (sub_le_self _ hs.le) hs.le).trans hC) (Q.W_pos 0).le
  have h₂ : 1 ≤ T^Lambda a * s^(-Lambda a) := by
    rw [rpow_neg hs.le,← div_eq_mul_inv]
    exact (one_le_div (rpow_pos_of_pos hs _)).mpr (rpow_le_rpow hs.le ht Q.lam.le)
  rw [gauged,state,renorm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (K_pos hp _).le) (rpow_nonneg hp.le (Lambda a)))
  rw [← mul_assoc,mul_div_cancel_right₀ _ (K_pos hp _).ne',mul_left_comm]
  exact (exp_le_exp.mpr (neg_le_neg h₁)).trans (le_mul_of_one_le_right (exp_pos _).le h₂)

end StableHeat.Gap

#print axioms StableHeat.Gap.ground_short

