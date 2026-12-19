import checks.ExceptionalCount
import checks.RadiusPrefixVariance

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}


lemma half_loss : 1/2 ≤ 1 - exp (-1) := by
  rw [exp_neg]
  have h : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have hk : (exp 1)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  linarith only [hk]

lemma loss_pos : 0 < 1-exp (-1) := lt_of_lt_of_le (by norm_num) half_loss

lemma deficit_slope (hd : 0 < δ) (hk : 12*k ≤ δ) (hl : 2*L^(a-1) ≤ k) :
    2*k + L^(1/p a) ≤ δ*(1-exp (-1))/2 := by
  simp only [p,one_div,inv_inv]
  linarith only [hk,hl,hd,mul_le_mul_of_nonneg_left half_loss hd.le]

lemma deficit_large (hL : 0 < L) (hx : 1/L < x) :
    1 - exp (-1) < 1 - exp (-L*x) := by
  apply sub_lt_sub_left
  rw [exp_lt_exp]
  linarith only [(div_lt_iff₀ hL).mp hx]

omit m in
lemma price_bad (hL : 0 < L) (hd : 0 < δ) (hR : 1/L ≤ R) (hr : 4/δ ≤ R)
    (X Y : Path Ω) (a ξ : ℝ) (J j : ℕ) (w : Ω) :
    (1-exp (-1)) * (if R < max (scaleBackground Y a ξ J j w)
      (radiusRatio X Y ξ J j w) then (1:ℝ) else 0) ≤
      1 - bg Y a L (epoch J j) (grid j) ξ w +
        ((1-exp (-1))*(δ/4)) * radiusRatio X Y ξ J j w := by
  have hn := radius_nonneg X Y ξ J j w
  have hk : 0 ≤ 1 - bg Y a L (epoch J j) (grid j) ξ w :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (eval_nn _ (screenTest_data a hL (grid_pos _) _).nn)))
  have hw := loss_pos
  split
  · rename_i he
    rw [mul_one]
    rcases lt_max_iff.mp he with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [Dyadic.terminal_formula]
      exact (deficit_large hL (hR.trans_lt h)).le
    · apply le_add_of_nonneg_of_le hk
      rw [mul_assoc]
      exact le_mul_of_one_le_right hw.le (by nlinarith only [(div_lt_iff₀ hd).mp (hr.trans_lt h)])
  rw [mul_zero]
  positivity

end StableHeat.Growth

#print axioms StableHeat.Growth.half_loss
#print axioms StableHeat.Growth.deficit_slope
#print axioms StableHeat.Growth.deficit_large
#print axioms StableHeat.Growth.price_bad

