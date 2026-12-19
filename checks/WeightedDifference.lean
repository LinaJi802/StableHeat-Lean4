import checks.EarlyProfile
import checks.RateIncrement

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

theorem smoothed_test_difference (H : FinalFlow Q s T V D) (G : FinalFlow Q s T W D)
    (hI : 0 ≤ I) (hv : Cost s T V W I) (hu : Cost s T W V I) (F : ℝ →ᵇ ℝ) :
    ‖H.endTest F - G.endTest F‖ ≤ (exp I - 1)*smoothingC a D*‖inclusion F‖ := by
  obtain ⟨w,hk,he,hb⟩ := signed_difference H.toRegime G.toRegime
    (H.solution F) (G.solution F) ((H.start F).trans (G.start F).symm) hI hv hu
  have hc : Covered a s (w s) := by
    rw [he,H.start]
    exact (incoming_covered H.hs a F).abs
  have hm := hc.mem H.hs (hk.seg.bb s (left_mem_Icc.mpr H.ht)).meas
  have heq : ‖hm.toLp _‖ = ‖inclusion F‖ := by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [norm_ae hm.coeFn_toLp,norm_ae (inclusion_ae F),gauged_abs H.hs he,normSq_abs,
        gauged_start H.hs (H.start F)]
  have hi := sub_nonneg.mpr (one_le_exp_iff.mpr hI)
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg (mul_nonneg hi (smoothingC_nn _ _)) (norm_nonneg _))).mpr fun z => ?_
  have hh := gauged_domination (u := fun t y => H.path F t y - G.path F t y) H.positive hb a z
  rw [gauged_sub] at hh
  have hs := G.smoothing hk hc hm.coeFn_toLp z
  rw [heq] at hs
  change ‖H.endTest F z - G.endTest F z‖ ≤ _
  rw [Real.norm_eq_abs,H.endTest_eq,G.endTest_eq,← mul_sub,abs_mul,weight,
    abs_of_pos (exp_pos _),mul_assoc (exp I-1)]
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hi)) (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs hi

end StableHeat.Gap

#print axioms StableHeat.Gap.smoothed_test_difference

