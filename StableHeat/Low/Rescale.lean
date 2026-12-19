import StableHeat.Low.Sign

/-! Exact spatial dilation for the retained jumps. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands Geometric
variable {a h x U k : ℝ} {f g : ℝ → ℝ}

lemma retain_iff (a) (hh : 0 < h) (x f g z) :
    Both.keep (rescale a h x f) (rescale a h x g) z ↔ retain h x f g (x+√h*z) := by
  have hp := rpow_pos_of_pos hh (γ a)
  rw [Both.keep,Both.sum_eq _ hh,Both.diff_eq _ hh,retain,abs_div,abs_of_pos hp,
    div_right_comm (A _ _ _ _),div_lt_div_iff_of_pos_right hp]
  simp only [rescale,rpow_neg hh.le,← div_eq_inv_mul,← sub_div,div_mul_div_comm]
  rw [div_le_iff₀ (mul_pos hp hp),zero_mul]

lemma kernel_dilate (a) (hh : 0 < h) (x z) :
    √h * (heatTest h x (x+√h*z))^a = heatPow a h * Heat.K 1 z^a := by
  have he := Heat.K_rescale hh.le 1 z
  rw [mul_one] at he
  rw [heatTest,add_sub_cancel_left,he,mul_rpow (by positivity)
    (Heat.K_pos zero_lt_one z).le,← mul_assoc,inv_rpow (sqrt_nonneg _),
    ← div_eq_mul_inv,← rpow_one (√h),← rpow_mul (sqrt_nonneg _),one_mul,
    ← rpow_sub (sqrt_pos.mpr hh),sqrt_eq_rpow,← rpow_mul hh.le,heatPow]
  ring_nf

lemma minus_dilate (ha : 1 < a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x z) :
    √h * |minus a h x f g (x+√h*z)|^a =
      heatPow a h*h^γ a * (Heat.K 1 z^a * coeff a (rescale a h x f z) (rescale a h x g z)) := by
  rw [minus_eq _ hh,← mul_assoc,kernel_dilate a hh]
  unfold rescale
  rw [coeff_scale (zero_lt_one.trans ha) (rpow_nonneg hh.le _) (hf.nn _) (hg.nn _),
    rpow_neg hh.le]
  have hp := rpow_pos_of_pos hh (γ a)
  field_simp

namespace Tune
variable (q : Tune)
lemma rate_dilate (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hu : 0 ≤ U) :
    heatPow a h*h^γ a * (U/(2*q.L))^(1-a) =
    (2*q.L)^(a-1) * h^(Lambda a-1-Rr a) * (U/h^γ a)^(1-a) := by
  have hl := q.L_pos
  have he : Lambda a-1-Rr a = (1-a)/2+γ a+γ a*(1-a) := by
    refine ((scaling_identities (l := Lambda a) ha).2.2.1).symm.trans ?_
    ring
  rw [he,rpow_add hh,rpow_add hh,rpow_mul hh.le (γ a) (1-a),heatPow,
    div_rpow hu (by positivity),div_rpow hu (by positivity),show a-1=-(1-a) by ring,
    rpow_neg (by positivity : 0 ≤ 2*q.L)]
  have hp := rpow_pos_of_pos (rpow_pos_of_pos hh (γ a)) (1-a)
  field_simp

lemma retained_bound (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (hu : 0 < A h x f g) (hb : A h x f g ≤ q.B) (z) :
    √h*q.kept a h x f g (x+√h*z) ≤
      (2*q.L)^(a-1) * h^(Lambda a-1-Rr a) *
        Both.sum (rescale a h x f) (rescale a h x g)^(1-a) *
        Both.energy a (rescale a h x f) (rescale a h x g) z := by
  have hl := q.L_pos
  rw [Both.sum_eq _ hh,← q.rate_dilate ha hh hu.le]
  unfold Both.energy kept
  by_cases hk : retain h x f g (x+√h*z)
  · rw [ite_eq_left hk,ite_eq_left ((retain_iff a hh x f g z).mpr hk),scalar,← mul_assoc,minus_dilate ha.1 hh hf hg,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (rpow_nonneg (Heat.K_pos zero_lt_one _).le _)
      (coeff_nn _ _ _))
    exact mul_le_mul_of_nonneg_left ((q.multiplier_le ha.1 hu.le _ _).trans
      (rpow_le_rpow_of_nonpos (by positivity) (q.σ_low hu.le hb) (sub_nonpos.mpr ha.1.le)))
        (mul_nonneg (heatPow_pos _ hh).le (by positivity))
  · rw [ite_eq_right hk,ite_eq_right (mt (retain_iff a hh x f g z).mp hk),mul_zero,mul_zero]

end Tune
end StableHeat.Jump
