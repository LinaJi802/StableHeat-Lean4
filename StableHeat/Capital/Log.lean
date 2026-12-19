import StableHeat.Capital.Transfer

/-! Control of the negative part of the truncated logarithm under the biased law. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}


def capped (b x y : ℝ) := min b (log (y/x))

lemma log_bound (hx : 0 < x) (hy : 0 ≤ y) : -x ≤ y*log (y/x) := by
  rcases hy.eq_or_lt with h|h
  · rw [← h,zero_mul]; linarith
  have hh := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hx h)) h.le
  rw [sub_mul,div_mul_cancel₀ _ h.ne',log_div hx.ne' h.ne'] at hh
  rw [log_div h.ne' hx.ne']; linarith

lemma cap_bound (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 ≤ y) :
    b*upperPart (exp b*x) y - x ≤ y*capped b x y := by
  rw [upperPart,capped]
  split
  · next he =>
      have hp : 0 < y := (mul_pos (exp_pos _) hx).trans_le he
      have hi := (le_log_iff_exp_le (div_pos hp hx)).mpr ((le_div_iff₀ hx).mpr he)
      rw [min_eq_left hi,mul_comm y]; exact sub_le_self _ hx.le
  · simp only [mul_zero,zero_sub]
    rw [mul_min_of_nonneg _ _ hy]
    exact le_min ((neg_nonpos.mpr hx.le).trans (mul_nonneg hy hb)) (log_bound hx hy)

lemma cap_abs (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 ≤ y) :
    |y*capped b x y| ≤ b*y+x := by
  have hi := cap_bound hb hx hy
  have ht := mul_nonneg hb (part_nn (mul_pos (exp_pos b) hx).le y)
  have hu := mul_le_mul_of_nonneg_left (min_le_left b (log (y/x))) hy
  unfold capped at *
  exact abs_le.mpr ⟨by linarith only [hi,ht,mul_nonneg hy hb],by linarith only [hu,hx]⟩

lemma capped_meas (b) : Measurable (fun w : ℝ × ℝ => capped b w.1 w.2) := by
  unfold capped; fun_prop

namespace Share
variable (q₀ : Share H m₀)
include q₀

lemma gain (hb : 0 ≤ b) (hw : ε*m₀ ≤ win P 1 X Y 1 (exp b*m₀)) :
    Integrable (fun ω => capped b m₀ (capital X Y 1 ω)) (shifted P X Y m₀) ∧
    b*ε-1 ≤ ∫ ω, capped b m₀ (capital X Y 1 ω) ∂shifted P X Y m₀ := by
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hc := H.cap_int ht
  have hm := H.cap_read ht.1
  have hf : Measurable[ℱ 1] (fun ω => capped b m₀ (capital X Y 1 ω)) :=
    (capped_meas b).comp (measurable_const.prodMk hm)
  have hi : Integrable (fun ω => capital X Y 1 ω*capped b m₀ (capital X Y 1 ω)) P := by
    refine ((hc.const_mul b).add (integrable_const m₀)).mono'
      ((hm.mul hf).mono (ℱ.le _) le_rfl).aestronglyMeasurable ?_
    filter_upwards [H.capital_nn ht] with ω hh
    rw [Real.norm_eq_abs]; exact cap_abs hb q₀.positive hh
  refine ⟨q₀.integrate ht hf hi,?_⟩
  rw [q₀.expect ht hf,le_div_iff₀ q₀.positive]
  have he := H.win_budget (Stake.oneStake P ℱ 0) ht (mul_pos (exp_pos b) q₀.positive).le
  refine le_trans ?_ (integral_mono_ae ((he.int.const_mul b).sub (integrable_const m₀)) hi ?_)
  · rw [integral_sub' (he.int.const_mul b) (integrable_const m₀),integral_const_mul,integral_const,probReal_univ,one_smul]
    unfold win at hw
    linarith only [mul_le_mul_of_nonneg_left hw hb]
  · filter_upwards [H.capital_nn ht] with ω hh
    simp only [Pi.sub_apply,Pi.one_apply,one_mul]
    exact cap_bound hb q₀.positive hh

end Share
end StableHeat.Growth
