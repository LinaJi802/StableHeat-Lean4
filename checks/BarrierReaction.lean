import checks.ShiftedBarrier


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma rate_large (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t)
    (hL : (a-1)^(-p a)*t^(-p a) ≤ y) : p a/t ≤ y^(a-1) := by
  have hp := sub_pos.mpr ha.1
  have he := rpow_le_rpow (mul_pos (rpow_pos_of_pos hp _) (rpow_pos_of_pos ht _)).le hL hp.le
  refine le_trans (le_of_eq ?_) he
  rw [← mul_rpow hp.le ht.le,← rpow_mul (mul_pos hp ht).le,neg_mul,p_mul ha.1,
    rpow_neg_one,p]
  field_simp

lemma shield_large (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s+k) (ht : 0 < t+k)
    (d : ℝ) (hd : d ∈ Icc (0:ℝ) (1/2))
    (hu : (a-1)^(-p a)*(t+k)^(-p a) ≤ shield (p a) d k (wall a) R t y) :
    0 ≤ (shield_classical hs (p a) d (wall a) R).residual t y +
      (shield (p a) d k (wall a) R t y)^a := by
  have hn := shield_nn (wall_pos ha).le ht (p a) d R y
  have h₁ : 0 ≤ d*(1-2*d)*(y-R)^2/(t+k)^2 :=
    div_nonneg (mul_nonneg (mul_nonneg hd.1 (by linarith [hd.2])) (sq_nonneg _)) (sq_nonneg _)
  have h₂ := rate_large ha ht hu
  rw [shield_heat,rpow_split ha.1 hn,mul_comm (_ ^ (a-1)),← mul_add]
  apply mul_nonneg hn
  rw [sub_div]
  linarith only [h₁,h₂,div_nonneg hd.1 ht.le]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.rate_large
#print axioms StableHeat.Growth.Sampling.shield_large

