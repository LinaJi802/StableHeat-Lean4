import checks.LossWithRadius


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma radius_tail (hd : 0 < d) (hl : 1 ≤ log b)
    (ht : t = spreadTime d*log b) (x) :
    -(1/2)*(√(1+t)*x)^2/(t+d) ≤ -(5/16)*x^2 := by
  have hv := zero_lt_one.trans_le hl
  have hu : 0 < t := by rw [ht,spreadTime]; positivity
  have hh := mul_le_mul_of_nonneg_right (width_ratio hd hl ht) (sq_nonneg x)
  rw [mul_pow,sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div (1+t),le_div_iff₀ (by positivity)] at hh
  linarith only [hh,mul_nonneg (add_pos hu hd).le (sq_nonneg x)]

lemma shield_loss (hd : 0 < d) (hb : 0 < b) (hl : 1 ≤ log b) (hc : 0 ≤ C)
    (ht : t = spreadTime d*log b) (x) :
    shield (1/2) (1/2) d (C*√(2*d)/b) 0 t (√(1+t)*x) ≤
      C*√(2*d)/b*exp (-(5/16)*x^2) := by
  have ht' : 1 ≤ t := (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ spreadTime d by unfold spreadTime;linarith) hl).trans_eq ht.symm
  rw [shield,sub_zero]
  have he : (t+d)^(-(1/2:ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos
    (by linarith) (by norm_num)
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) he)
    (exp_le_exp.mpr (radius_tail hd hl ht x)) (exp_pos _).le (by positivity)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.radius_tail
#print axioms StableHeat.Growth.Sampling.shield_loss

