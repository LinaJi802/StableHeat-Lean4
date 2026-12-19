import StableHeat.Aim.Pole

/-! Gaussian windows for the initial data, centered at the beginning of the interval. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {S ξ : ℝ}

def window (d h x y : ℝ) := exp (-d*((y-x)/√h)^2)

lemma window_pos (d h x y) : 0 < window d h x y := exp_pos _
lemma window_le (hd : 0 ≤ d) (h x y) : window d h x y ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sq_nonneg _))
lemma window_ct (d h x) : Continuous (window d h x) := by unfold window; fun_prop
lemma window_data (hd : 0 ≤ d) (h x) : Data (window d h x) :=
  ⟨BB.of_nonneg (window_ct _ _ _).measurable (fun _ => (window_pos _ _ _ _).le)
    (window_le hd h x),fun _ => (window_pos _ _ _ _).le⟩

namespace Focus
variable (U : Focus S h ξ T x)
include U

lemma time_pos (hh : 0 < h) : 0 < T-S := by linarith [U.lower]

lemma sq : (x-ξ)^2 ≤ h :=
  by
    have hh : 0 ≤ h := by linarith [U.lower,U.upper]
    nlinarith only [sq_abs (x-ξ),U.center,abs_nonneg (x-ξ),sq_sqrt hh]

lemma lower_window (hh : 0 < h) (y) :
    exp (-2)*window 2 h ξ y ≤ StableHeat.weight ((y-x)/√(T-S)) := by
  have ht := U.time_pos hh
  have he : (y-x)^2/(T-S) ≤ 4*((y-ξ)^2/h)+4 := by
    apply (div_le_div_of_nonneg_left (sq_nonneg _) (half_pos hh) U.lower).trans
    field_simp
    nlinarith only [U.sq,sq_nonneg (y-ξ+(x-ξ))]
  rw [window,StableHeat.weight,← exp_add,exp_le_exp,div_pow,div_pow,sq_sqrt hh.le,
    sq_sqrt ht.le,neg_div]
  linarith

lemma upper_window (hh : 0 < h) (y) :
    exp (-(1/3)*((y-x)/√(T-S))^2) ≤ exp 1 * window (1/32) h ξ y := by
  have ht := U.time_pos hh
  have he : (y-ξ)^2/h ≤ 2*((y-x)^2/(T-S))+2 := by
    have hu := div_le_div_of_nonneg_left (sq_nonneg (y-x)) ht (by linarith [U.upper] : T-S ≤ h)
    have hv : (y-ξ)^2/h ≤ 2*((y-x)^2/h)+2 := by
      field_simp
      nlinarith only [U.sq,sq_nonneg ((y-x)-(x-ξ))]
    linarith
  rw [window,← exp_add,exp_le_exp,div_pow,div_pow,sq_sqrt ht.le,sq_sqrt hh.le]
  linarith only [he,div_nonneg (sq_nonneg (y-x)) ht.le]

lemma power (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) :
    (T-S)^(-p a) ∈ Icc (h^(-p a)) (2^p a*h^(-p a)) := by
  have hp := neg_nonpos.mpr (zero_le_one.trans (one_lt_p ha).le)
  refine ⟨rpow_le_rpow_of_nonpos (U.time_pos hh) (by linarith [U.upper]) hp,
    (rpow_le_rpow_of_nonpos (half_pos hh) U.lower hp).trans_eq ?_⟩
  rw [div_rpow hh.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]

end Focus
end StableHeat.Growth
