import checks.WeightedDifference

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}
variable {W : SpaceTime}

theorem smoothed_difference (H : FinalFlow Q s T V D) (G : FinalFlow Q s T W D)
    (hI : 0 ≤ I) (hv : Cost s T V W I) (hu : Cost s T W V I) (U : GaussianSpace) :
    ‖H.smoothed U - G.smoothed U‖ ≤ (exp I - 1)*smoothingC a D*‖U‖ := by
  refine dense_inclusion.induction_on (p := fun y =>
    ‖H.smoothed y - G.smoothed y‖ ≤ (exp I - 1)*smoothingC a D*‖y‖) U
      (isClosed_le (H.smoothed.continuous.sub G.smoothed.continuous).norm
        (continuous_const.mul continuous_norm)) ?_
  intro F
  rw [H.smoothed_tests,G.smoothed_tests]
  exact smoothed_test_difference H G hI hv hu F

theorem observe_difference (H : FinalFlow Q s T V D) (G : FinalFlow Q s T W D)
    (hI : 0 ≤ I) (hv : Cost s T V W I) (hu : Cost s T W V I) (μ x) (U : GaussianSpace) :
    |H.observe μ x U - G.observe μ x U| ≤
      (exp I - 1)*(SPDE.mass μ*smoothingC a D)*‖U‖ := by
  rw [FinalFlow.observe,FinalFlow.observe,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← map_sub,← Real.norm_eq_abs]
  exact ((viewAt μ T x).le_of_opNorm_le (viewAt_bound μ T x) _).trans
    ((mul_le_mul_of_nonneg_left (smoothed_difference H G hI hv hu U)
      (SPDE.mass_nn μ)).trans_eq (by ring))

end StableHeat.Gap

#print axioms StableHeat.Gap.smoothed_difference
#print axioms StableHeat.Gap.observe_difference

