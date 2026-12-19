import checks.PathRegular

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

lemma half_open : s < T := H.long.trans_lt (last_unit H.positive rfl).2.1

lemma weighted_bound (F : ℝ →ᵇ ℝ) (z) :
    |weight z * gauged a (H.path F) T z| ≤ smoothingC a D * ‖inclusion F‖ := by
  rw [abs_mul,weight,abs_of_pos (exp_pos _)]
  apply H.smoothing (H.solution F)
  · rw [H.start]
    exact incoming_covered H.hs _ _
  · rw [gauged_start H.hs (H.start F)]
    exact inclusion_ae F

lemma continuous_profile (F : ℝ →ᵇ ℝ) :
    Continuous (fun z => weight z * gauged a (H.path F) T z) := by
  have hc := solution_continuous H.toRegime H.half_open (H.solution F) (H.start F)
  refine Continuous.mul ?_ (continuous_const.mul (Continuous.div (hc.comp
    (continuous_const.mul continuous_id')) ?_ fun z => (K_pos H.positive _).ne'))
  · change Continuous weight
    unfold weight; fun_prop
  · change Continuous (fun z => K T (√T*z))
    unfold K; fun_prop

def endTest (F : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_,H.continuous_profile F⟩
    (2*(smoothingC a D * ‖inclusion F‖)) fun x y => by
      rw [Real.dist_eq,two_mul]
      exact (abs_sub ..).trans (add_le_add (H.weighted_bound F x) (H.weighted_bound F y))

lemma endTest_eq (F : ℝ →ᵇ ℝ) (z) :
    H.endTest F z = weight z * gauged a (H.path F) T z := rfl

lemma endTest_le (F : ℝ →ᵇ ℝ) : ‖H.endTest F‖ ≤ smoothingC a D * ‖inclusion F‖ := by
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (smoothingC_nn _ _)
    (norm_nonneg _))).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  exact H.weighted_bound F x

end FinalFlow

end StableHeat.Gap

#print axioms StableHeat.Gap.FinalFlow.continuous_profile
#print axioms StableHeat.Gap.FinalFlow.endTest_le

