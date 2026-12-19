import checks.RayCurvature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

lemma slope_monotone (hb : 0 < b) (hι : |ι| = 1) (x) : Monotone (raySlope b x ι) := by
  refine monotone_of_hasDerivAt_nonneg (ray_second hb hι x) ?_
  exact fun t => div_nonneg (sq_nonneg _) (pow_nonneg (N_nn _ _) _)

theorem slope_limit (hb : 0 < b) (hι : |ι| = 1) (x : ℝ) :
    Tendsto (raySlope b x ι) atTop (𝓝 1) := by
  have hu : Tendsto (fun t => rayK b (x+ι*t) ι) atTop atTop := by
    refine tendsto_atTop_mono (f := fun t => b+(ι*x+t)) ?_
      (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _ tendsto_id))
    intro t
    rw [rayK,on_ray _ _ hι]
    exact add_le_add le_rfl (le_max_left _ _)
  have hv := ((hu.const_div_atTop b).pow 2).const_mul 4
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hv
  have he : Tendsto (fun t => 1-raySlope b x ι t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun _ => (total_increase hb hι _).1.le) (fun _ => (total_increase hb hι _).2)
  simpa using he.const_sub 1

lemma curvature_cont (hb : 0 < b) (x ι) : Continuous (rayCurvature b x ι) := by
  unfold rayCurvature
  exact continuous_const.div (show Continuous (fun t => N (x+ι*t) b ^ 3) by
    unfold N; fun_prop) (fun t => pow_ne_zero 3 (N_pos (x+ι*t) hb).ne')

lemma slope_increment (hb : 0 < b) (hι : |ι| = 1) (x) (ht : 0 ≤ t) :
    0 ≤ raySlope b x ι t - raySlope b x ι 0 ∧
    raySlope b x ι t - raySlope b x ι 0 ≤ 8*(b/rayK b x ι)^2/rayK b x ι*t ∧
    raySlope b x ι t - raySlope b x ι 0 ≤ 4*(b/rayK b x ι)^2 := by
  refine ⟨sub_nonneg.mpr (slope_monotone hb hι x ht),?_,?_⟩
  · have hi := (curvature_cont hb x ι).intervalIntegrable (μ := volume) 0 t
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => ray_second hb hι x r) hi]
    exact (intervalIntegral.integral_mono_on ht hi (continuous_const.intervalIntegrable _ _)
      (fun r hr => (ray_curvature_bound hb hι x hr.1).2)).trans_eq
        (by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm])
  have hu : raySlope b x ι t ≤ 1 := sub_nonneg.mp (total_increase hb hι _).1.le
  refine (sub_le_sub_right hu _).trans ?_
  simpa [raySlope] using (total_increase hb hι x).2

end Details

end Manuscript

#print axioms Manuscript.Details.slope_monotone
#print axioms Manuscript.Details.slope_limit
#print axioms Manuscript.Details.curvature_cont
#print axioms Manuscript.Details.slope_increment

