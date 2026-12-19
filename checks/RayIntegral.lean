import checks.SlopeAlongRay

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

def scalarRemainder (b x ι t : ℝ) :=
  smoothAbs b (x+ι*t)-smoothAbs b x-ι*t*deriv (smoothAbs b) x

lemma ray_integral (hb : 0 < b) (hι : |ι| = 1) (x t) :
    scalarRemainder b x ι t = ∫ u in (0:ℝ)..t, raySlope b x ι u - raySlope b x ι 0 := by
  have hh : Continuous (raySlope b x ι) :=
    continuous_iff_continuousAt.mpr fun u => (ray_second hb hι x u).continuousAt
  have hi := hh.intervalIntegrable (μ := volume) 0 t
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ray_deriv hb x ι u) hi,
    intervalIntegral.integral_const,smul_eq_mul,scalarRemainder,(smooth_x hb x).deriv]
  simp only [raySlope,rayValue,mul_zero,add_zero,sub_zero]
  ring

theorem one_sided_integrated (hb : 0 < b) (hι : |ι| = 1) (x) (ht : 0 ≤ t) :
    0 ≤ scalarRemainder b x ι t ∧
    scalarRemainder b x ι t ≤ 4*(b/rayK b x ι)^2*min (t^2/rayK b x ι) t := by
  have hh : Continuous (raySlope b x ι) :=
    continuous_iff_continuousAt.mpr fun u => (ray_second hb hι x u).continuousAt
  have hi := (hh.sub (continuous_const (y := raySlope b x ι 0))).intervalIntegrable
    (μ := volume) 0 t
  rw [ray_integral hb hι,mul_min_of_nonneg _ _ (by positivity),le_min_iff]
  refine ⟨intervalIntegral.integral_nonneg ht (fun u hu => (slope_increment hb hι x hu.1).1),?_,?_⟩
  · have hc := (show Continuous (fun u : ℝ => 8*(b/rayK b x ι)^2/rayK b x ι*u) by
      fun_prop).intervalIntegrable (μ := volume) 0 t
    refine (intervalIntegral.integral_mono_on ht hi hc
      (fun u hu => (slope_increment hb hι x hu.1).2.1)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  refine (intervalIntegral.integral_mono_on ht hi intervalIntegrable_const
    (fun u hu => (slope_increment hb hι x hu.1).2.2)).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]

end Details

end Manuscript

#print axioms Manuscript.Details.ray_integral
#print axioms Manuscript.Details.one_sided_integrated

