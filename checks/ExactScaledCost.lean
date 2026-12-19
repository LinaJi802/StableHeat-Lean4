import checks.ScaledCost
import checks.ScaledLevy


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def lambdaCharge (D : ℝ) : Kernel := fun _ x z => quadratic (x/D*z)

set_option maxHeartbeats 800000 in
lemma lambda_regular (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) : regular a V f g (lambdaCharge D) := by
  refine of_bound (mark_field S hv a ?_) ((star_int S ha hv hD).const_mul (costFactor a)) ?_
  · unfold lambdaCharge quadratic; fun_prop
  filter_upwards [S.order] with y hy
  have hp := div_nonneg (dx_nn S ha hv hy) hD.le
  simp only [bySite,field,lambdaCharge,star]
  refine ⟨scaled_quad_int ha hp,(Levy.ae_pos a).mono fun _ hz =>
    quad_nn (mul_nonneg hp hz.le),(scaled_quad ha hp).le⟩

lemma lambda_scale (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (hr : 0 ≤ r) :
    (∫ q, (dx a V f g q.1/D*q.2)^2/(1+dx a V f g q.1/D*q.2) ∂dI a r)
      = costFactor a * Istar a D r V f g := by
  change (∫ q, field a V f g (lambdaCharge D) q ∂dI a r) = _
  rw [full_integral hr,(lambda_regular S ha hv hD).eq,Istar,mul_left_comm (costFactor a),
    ←integral_const_mul (costFactor a)]
  refine congrArg (r * ·) (integral_congr_ae ?_)
  filter_upwards [S.order] with y hy
  simp only [bySite,field,lambdaCharge,star]
  exact scaled_quad ha (div_nonneg (dx_nn S ha hv hy) hD.le)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.lambda_regular
#print axioms StableHeat.Growth.Sampling.lambda_scale

