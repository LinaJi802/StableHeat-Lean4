import StableHeat.Both.Mark
import StableHeat.Jump.Power

/-!
# Cutoff at a fixed mass, applied after taking the stable coefficient
-/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE.Dynkin Levy
open scoped ENNReal
variable {a d x y z : ℝ}

def J (a d x z : ℝ) := max (root a x*z-d) 0
def count (a d : ℝ) := cAlpha a * d^(-a)/a
def kill (a d : ℝ) := cAlpha a * d^(1-a)/(a*(a-1))
def err (a d : ℝ) := cAlpha a * d^(2-a)*(1/(2-a)+1/a)

lemma count_pos (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) : 0 < count a d := by
  have := c_pos ha
  have := zero_lt_one.trans ha.1
  unfold count; positivity

lemma kill_pos (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) : 0 < kill a d := by
  have := c_pos ha
  have := zero_lt_one.trans ha.1
  have := sub_pos.mpr ha.1
  unfold kill; positivity

lemma err_pos (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) : 0 < err a d := by
  have := c_pos ha
  have := zero_lt_one.trans ha.1
  have := sub_pos.mpr ha.2
  unfold err; positivity

lemma err_limit (ha : a ∈ Ioo (1:ℝ) 2) : Tendsto (err a) (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun d : ℝ => d^(2-a)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (sub_pos.mpr ha.2)
  simpa only [mul_zero,zero_mul] using! (hu.const_mul (cAlpha a)).mul_const (1/(2-a)+1/a)

lemma J_nn (a d x z) : 0 ≤ J a d x z := le_max_right _ _
lemma J_le (a) (hd : 0 ≤ d) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    J a d x z ≤ root a x*z :=
  max_le (sub_le_self _ hd) (mul_nonneg (root_nonneg _ hx) hz)
lemma J_pos (a d x z) : 0 < J a d x z ↔ d < root a x*z := by
  simp [J,sub_pos]
lemma J_mono (ha : 0 < a) (d) (hy : 0 ≤ y) (hle : y ≤ x) (hz : 0 ≤ z) :
    J a d y z ≤ J a d x z :=
  max_le_max (sub_le_sub (mul_le_mul_of_nonneg_right (Jump.root_mono ha hy hle) hz) le_rfl) le_rfl

lemma sub_le (ha : 0 < a) (d) (hy : 0 ≤ y) (hle : y ≤ x) (hz : 0 ≤ z) :
    J a d x z - J a d y z ≤ (root a x-root a y)*z := by
  have hu := mul_le_mul_of_nonneg_right (Jump.root_mono ha hy hle) hz
  rw [J,J,sub_mul]
  rcases le_total (root a x*z-d) 0 with h|h
  · rw [max_eq_right h]; linarith [le_max_right (root a y*z-d) 0]
  · rw [max_eq_left h]; linarith [le_max_left (root a y*z-d) 0]

lemma coeff (ha : 1 < a) (hy : 0 ≤ y) (hle : y ≤ x) :
    let g := root a x-root a y
    g^a ≤ x-y ∧ a*y^(1-1/a)*g ≤ x-y ∧ x^(1-1/a)*g ≤ x-y ∧
      x-y ≤ a*x^(1-1/a)*g := by
  have hp := zero_lt_one.trans ha
  have hx := hy.trans hle
  have h := Jump.root_mono hp hy hle
  have hh := Jump.coeff_order ha hy hle
  rw [Jump.coeff,abs_of_nonneg (sub_nonneg.mpr h)] at hh
  have he (z) (hz : 0 ≤ z) : (root a z)^(a-1) = z^(1-1/a) := by
    rw [root,← rpow_mul hz,show 1/a*(a-1) = 1-1/a by field_simp]
  refine ⟨hh,?_,?_,?_⟩
  · have hv := Heat.slope_convex ha (root_nonneg a hy) h
    rwa [he y hy,root_pow hp hx,root_pow hp hy] at hv
  · rw [mul_sub,← he _ hx,← Heat.rpow_split ha (root_nonneg _ hx),root_pow hp hx]
    refine sub_le_sub_left ?_ _
    exact (show y = (root a y)^(a-1)*root a y by
      rw [← Heat.rpow_split ha (root_nonneg _ hy),root_pow hp hy]).trans_le
        (mul_le_mul_of_nonneg_right (rpow_le_rpow (root_nonneg _ hy) h
          (by linarith)) (root_nonneg _ hy))
  · rw [← he _ hx]
    conv_lhs => rw [← root_pow hp hx,← root_pow hp hy]
    have hv := root_nonneg a hy
    generalize root a y = v at *
    generalize root a x = w at *
    rcases h.eq_or_lt with rfl|hlt
    · simp
    obtain ⟨c,hc,hq⟩ := exists_deriv_eq_slope (fun z : ℝ => z^a) hlt
      (continuous_id'.rpow_const (fun _ => .inr hp.le)).continuousOn
      (fun _ _ => (hasDerivAt_rpow_const (.inr ha.le)).differentiableAt.differentiableWithinAt)
    rw [(hasDerivAt_rpow_const (.inr ha.le)).deriv] at hq
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hq.symm.trans_le
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (hv.trans hc.1.le) hc.2.le (sub_nonneg.mpr ha.le)) hp.le))

end StableHeat.Cut
