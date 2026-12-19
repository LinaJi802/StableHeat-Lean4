import checks.BoundedReading

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

namespace FinalFlow
variable (H : FinalFlow Q s T V D)
include H

def observe (μ : SPDE.State) (x : ℝ) : GaussianSpace →L[ℝ] ℝ :=
  (viewAt μ T x).comp H.smoothed

theorem observe_norm (μ : SPDE.State) (x) :
    ‖H.observe μ x‖ ≤ SPDE.mass μ * smoothingC a D :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (viewAt_bound ..) H.uniform_bound (norm_nonneg _) (SPDE.mass_nn _))

theorem observe_eq (μ : SPDE.State) (x) (U : GaussianSpace) :
    H.observe μ x U = ell μ T x (H.representative U) := by
  change SPDE.eval μ (fun y => H.smoothed U ((y-x)/√T)) = _
  rw [SPDE.eval,ell]
  apply integral_congr_ae
  filter_upwards with y
  rw [representative,weight,mul_div_cancel₀ _ (exp_pos _).ne']

theorem observe_agrees (μ : SPDE.State) (x)
    (hf : Continuous f) (he : ⇑(H.evolution U) =ᵐ[m] f) :
    H.observe μ x U = ell μ T x f := by
  rw [H.observe_eq,H.rep_unique hf he.symm]

end FinalFlow

end StableHeat.Gap

#print axioms StableHeat.Gap.FinalFlow.observe_norm
#print axioms StableHeat.Gap.FinalFlow.observe_eq
#print axioms StableHeat.Gap.FinalFlow.observe_agrees

