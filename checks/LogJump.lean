import checks.GapMark

/-! Scalar entropy and log jump estimates for the two changes of law in
Step 2.  This includes the exact 1/144 and 7/18 constants. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def factor (b w : ℝ) := (1+b*w)/(1+w)
def ent (c : ℝ) := c * log c - c + 1
def residual (b w : ℝ) := (1+b*w)*log (1+w)-w
def logSquare (w : ℝ) := (1+w)*log (1+w)^2

lemma factor_range (hb : b ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w) :
    factor b w ∈ Icc b 1 := by
  have hp : 0 < 1+w := by positivity
  rw [factor,mem_Icc,le_div_iff₀ hp,div_le_one hp]
  constructor <;> nlinarith only [hb.2,mul_le_mul_of_nonneg_right hb.2 hw]

lemma factor_sq (hw : 0 ≤ w) (b) :
    (1+w)*(1-factor b w)^2 = (1-b)^2*quadratic w := by
  have : 0 < 1+w := by positivity
  unfold factor quadratic
  field_simp
  ring

lemma entropy_bound (hc : 0 < c) (hu : c ≤ 1) :
    ent c ∈ Icc 0 ((1-c)^2/(1+c)) ∧ |log c| ≤ (1-c)/c := by
  have hh := one_sub_inv_le_log_of_pos hc
  have he : 0 ≤ c⁻¹-1 := sub_nonneg.mpr (one_le_inv₀ hc |>.mpr hu)
  have hb := le_log_one_add_of_nonneg he
  rw [add_sub_cancel,log_inv,div_le_iff₀ (by linarith : 0 < c⁻¹-1+2)] at hb
  have ht := mul_le_mul_of_nonneg_left hb hc.le
  have ht' : 2*(1-c) ≤ -(log c)*(1+c) := by
    convert ht using 1 <;> field_simp
    ring
  rw [mem_Icc,le_div_iff₀ (by positivity),ent,abs_of_nonpos (log_nonpos hc.le hu),le_div_iff₀ hc]
  have hn := mul_le_mul_of_nonneg_left hh hc.le
  rw [mul_sub,mul_inv_cancel₀ hc.ne'] at hn
  refine ⟨⟨by linarith only [hn],?_⟩,by linarith only [hn]⟩
  linarith only [mul_le_mul_of_nonneg_left ht' hc.le]

theorem likelihood (hw : 0 ≤ w) :
    (1+w)*ent (factor (8/9) w) ∈ Icc 0 (quadratic w/144) ∧
    (1+(8/9)*w)*log (factor (8/9) w)^2 ≤ quadratic w/64 := by
  have hf := factor_range (b := 8/9) (by constructor <;> norm_num) hw
  have hp : 0 < factor (8/9) w := lt_of_lt_of_le (by norm_num) hf.1
  obtain ⟨he,hl⟩ := entropy_bound hp hf.2
  have hh : 0 ≤ 1+w := by positivity
  have hi := factor_sq hw (8/9)
  refine ⟨⟨mul_nonneg hh he.1,?_⟩,?_⟩
  · have ht := he.2.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : 0 < (16/9:ℝ))
      (by linarith only [hf.1]))
    linarith only [mul_le_mul_of_nonneg_left ht hh,hi]
  · have ht := hl.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hf.2)
      (by norm_num) hf.1)
    have hu := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hu
    have hi' := mul_le_mul_of_nonneg_left hu hh
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [hw] : 1+8/9*w ≤ 1+w)
      (sq_nonneg _)) ?_
    linarith only [hi',hi]

lemma logSquare_mono (hw : 0 ≤ w) (hu : w ≤ v) : logSquare w ≤ logSquare v := by
  have hn := Real.log_nonneg (le_add_of_nonneg_right hw)
  have hh := add_le_add (le_refl (1:ℝ)) hu
  exact mul_le_mul hh (pow_le_pow_left₀ hn (Real.log_le_log (by positivity) hh) 2)
    (sq_nonneg _) ((show 0 ≤ 1+w by positivity).trans hh)

lemma logSquare_nn (hw : 0 ≤ w) : 0 ≤ logSquare w :=
  mul_nonneg (by positivity) (sq_nonneg _)

lemma residual_bounds (hb : b ∈ Icc (8/9:ℝ) 1) (hw : 0 ≤ w) :
    (7/18)*quadratic w ≤ residual b w ∧ residual b w ≤ logSquare w := by
  have hh : 0 < 1+w := by positivity
  have h₁ := le_log_one_add_of_nonneg hw
  rw [div_le_iff₀ (by positivity)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hh) hh.le
  rw [mul_sub,mul_inv_cancel₀ hh.ne'] at h₂
  have hn := Real.log_nonneg (le_add_of_nonneg_right hw)
  have hu : quadratic w ≤ w*log (1+w) := by
    rw [quadratic,div_le_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_left h₂ hw]
  rw [residual,logSquare]
  refine ⟨?_,?_⟩
  · linarith only [h₁,hu,mul_le_mul_of_nonneg_right hb.1 (mul_nonneg hw hn)]
  · linarith only [mul_le_mul_of_nonneg_right hb.2 (mul_nonneg hw hn),
      log_one_add_le_self (by linarith : -1 < w),mul_le_mul_of_nonneg_right h₂ hn]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.likelihood
#print axioms StableHeat.Growth.Sampling.residual_bounds

