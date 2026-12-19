import checks.JoinedWall
import checks.EnvelopeDecay


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma radius_bound (hd : 0 < d) (hl : 1 ≤ log b)
    (ht : t = spreadTime d*log b) : radius d b ^ 2 ≤ 4*t := by
  have h₁ := zero_lt_one.trans_le hl
  rw [radius,mul_pow,sq_sqrt (by positivity),sq_sqrt h₁.le,ht,spreadTime]
  linarith

lemma radius_loss (hd : 0 < d) (hl : 1 ≤ log b) (x : ℝ)
    (ht : t = spreadTime d*log b) :
    -(3/8)*(Metric.infDist (√(1+t)*x) (Icc (-radius d b) (radius d b)))^2/t ≤
      15/2 - (5/16)*x^2 := by
  have h₀ := zero_lt_one.trans_le hl
  have hu : 0 < t := by rw [ht,spreadTime]; positivity
  have h := loss_sq (√(1+t)*x) (radius d b)
  rw [mul_pow,sq_sqrt (by positivity)] at h
  rw [interval_distance (by unfold radius; positivity),div_le_iff₀ hu]
  linarith only [h,radius_bound hd hl ht,sq_nonneg x]

lemma width_ratio (hd : 0 < d) (hl : 1 ≤ log b)
    (ht : t = spreadTime d*log b) : 3/4 ≤ (1+t)/(t+d) := by
  have hu : 3*(d+2) ≤ t :=
    (le_mul_of_one_le_right (by positivity) hl).trans_eq ht.symm
  rw [le_div_iff₀ (by linarith : 0 < t+d)]
  linarith

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.radius_bound
#print axioms StableHeat.Growth.Sampling.radius_loss
#print axioms StableHeat.Growth.Sampling.width_ratio

