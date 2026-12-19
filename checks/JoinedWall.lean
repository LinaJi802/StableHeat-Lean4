import checks.SquaredPositivePart
import checks.IntervalDistance


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def offsetWall (a R k t x : ℝ) :=
  wall a*(t+k)^(-p a)*exp (-(3/8)*(Metric.infDist x (Icc (-R) R))^2/(t+k))

lemma interval_sq (hR : 0 ≤ R) (x) :
    (Metric.infDist x (Icc (-R) R))^2 = posSq (x-R) + posSq (-x-R) := by
  rw [interval_distance hR]
  unfold posSq
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,max_eq_right (by linarith : -x-R ≤ 0)]
    ring
  rw [abs_of_nonpos hx,max_eq_right (by linarith : x-R ≤ 0)]
  ring

theorem offsetWall_smooth (hR : 0 ≤ R) (a k t : ℝ) : ContDiff ℝ 1 (offsetWall a R k t) := by
  have h₁ : ContDiff ℝ 1 (fun y => posSq (y-R)) :=
    posSq_smooth.comp (contDiff_id.sub contDiff_const)
  have h₂ : ContDiff ℝ 1 (fun y => posSq (-y-R)) :=
    posSq_smooth.comp (contDiff_id.neg.sub contDiff_const)
  unfold offsetWall
  simp_rw [interval_sq hR]
  exact contDiff_const.mul ((contDiff_const.mul (h₁.add h₂)).div_const _).exp

lemma offsetWall_inside (h : |x| ≤ R) (a k t : ℝ) :
    offsetWall a R k t x = wall a*(t+k)^(-p a) := by
  rw [offsetWall,Metric.infDist_zero_of_mem (abs_le.mp h)]
  simp

lemma offsetWall_start (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C)
    (hk : k ∈ Ioc 0 (advance a C)) (hx : |x| ≤ R) :
    C ≤ offsetWall a R k 0 x := by
  rw [offsetWall_inside hx,zero_add]
  exact advance_initial ha hc hk

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.interval_sq
#print axioms StableHeat.Growth.Sampling.offsetWall_smooth
#print axioms StableHeat.Growth.Sampling.offsetWall_inside
#print axioms StableHeat.Growth.Sampling.offsetWall_start

