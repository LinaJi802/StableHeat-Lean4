import checks.WeightedVersion
import checks.TerminalLower

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}
open SPDE ProbabilityTheory

def reading (μ : SPDE.State) (T x : ℝ) : (ℝ →ᵇ ℝ) →ₗ[ℝ] ℝ where
  toFun F := SPDE.eval μ (fun y => F ((y-x)/√T))
  map_add' F G := by
    have H (q : ℝ →ᵇ ℝ) : Integrable (fun y => q ((y-x)/√T)) (μ : Measure ℝ) :=
      (integrable_const ‖q‖).mono' (by fun_prop) (ae_of_all _ fun y => q.norm_coe_le_norm _)
    exact integral_add (H F) (H G)
  map_smul' c F := SPDE.eval_scale _ _ _

lemma reading_bound (μ : SPDE.State) (T x : ℝ) (F : ℝ →ᵇ ℝ) :
    ‖reading μ T x F‖ ≤ SPDE.mass μ * ‖F‖ := by
  rw [mul_comm,Real.norm_eq_abs]
  exact SPDE.bound_eval _ (fun y => by simpa using F.norm_coe_le_norm ((y-x)/√T))

def viewAt (μ : SPDE.State) (T x : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  (reading μ T x).mkContinuous _ (reading_bound μ T x)

lemma viewAt_bound (μ T x) : ‖viewAt μ T x‖ ≤ SPDE.mass μ :=
  LinearMap.mkContinuous_norm_le _ (SPDE.mass_nn _) (reading_bound μ T x)

namespace FinalFlow
variable (H : FinalFlow Q s T V D)
include H

theorem rep_unique (hf : Continuous f) (he : f =ᵐ[m] ⇑(H.evolution U)) :
    H.representative U = f :=
  Measure.eq_of_ae_eq ((gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0) ≠ 0)).ae_le
    ((H.representative_ae U).trans he.symm)) (H.representative_cont U) hf

end FinalFlow

end StableHeat.Gap

#print axioms StableHeat.Gap.reading_bound
#print axioms StableHeat.Gap.viewAt_bound
#print axioms StableHeat.Gap.FinalFlow.rep_unique

