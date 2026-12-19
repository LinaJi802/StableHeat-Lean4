import StableHeat.Jump.Convex

/-! When the local difference dominates the one-sided radius, the
supporting-plane gap controls a fixed fraction of the horizontal
directional energy. -/
noncomputable section
namespace StableHeat.Jump
open Real Set
variable {x b z c : ℝ}

lemma ny_gap (x z) (hb : 0 < b) :
    ny x b ^ 2 * |z| ≤ 2*(|z|-nx x b*z) := by
  have h : ny x b ^ 2 ≤ 2*(1-|nx x b|) := by
    linarith only [normal x hb,sq_abs (nx x b),sq_nonneg (1-|nx x b|)]
  have hl := le_abs_self (nx x b * z)
  rw [abs_mul] at hl
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg z),hl]

lemma ny_mul (x) (hb : 0 < b) : ny x b * b = ny x b ^ 2 * N x b := by
  have hp := N_pos x hb
  rw [ny]; field_simp

lemma gap_projection (hb : 0 < b) (hc : c ≤ 2*b) (hz : 8*reach x b z ≤ |z|) :
    (b / reach x b z)^2 * |z| ≤ 4 * slack x b z c := by
  have hp := N_pos x hb
  have hn := ny_nn x hb.le
  rw [slack,proj]
  by_cases hx : 0 < x*z
  · have hk : N x b ≤ reach x b z := by
      rw [reach,ite_eq_left hx,add_comm]
      simpa only [abs_of_pos hb] using N_le x b
    have hh : (b/reach x b z)^2 ≤ ny x b ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hb.le (hp.le.trans hk))
        (div_le_div_of_nonneg_left hb.le hp hk) _
    have hu : ny x b*c ≤ 2*ny x b^2*reach x b z := by
      linarith only [mul_le_mul_of_nonneg_left hc hn,ny_mul x hb,
        mul_le_mul_of_nonneg_left hk (sq_nonneg (ny x b))]
    linarith only [hu,ny_gap x z hb,abs_N₁ z c,mul_le_mul_of_nonneg_left hz (sq_nonneg (ny x b)),
      mul_le_mul_of_nonneg_right hh (abs_nonneg z)]
  · rw [reach,ite_eq_right hx,add_zero] at hz ⊢
    rw [div_self hb.ne']
    have hu : nx x b*z ≤ 0 := by
      rw [nx,div_mul_eq_mul_div]
      exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) hp.le
    have hk := (le_abs_self _).trans (ny_le x b)
    linarith only [hu,abs_N₁ z c,mul_le_mul_of_nonneg_left hc hn,
      mul_le_mul_of_nonneg_right hk hb.le,hz,abs_nonneg z]

end StableHeat.Jump
