import checks.TangentCost

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

lemma radius_b (hb : 0 < b) (x : ℝ) :
    HasDerivAt (N x) (ny x b) b := by
  refine (((hasDerivAt_id' b).pow 2).const_add (x^2) |>.sqrt
    (show x^2+b^2 ≠ 0 by positivity)).congr_deriv ?_
  simp only [ny,N,Pi.pow_apply]
  ring

lemma smooth_b (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun u => smoothAbs u x) (ny x b-1) b :=
  (radius_b hb x).sub (hasDerivAt_id' b)

lemma smooth_bb (hb : 0 < b) (x : ℝ) :
    HasDerivAt (deriv (fun u => smoothAbs u x)) (x^2/N x b^3) b := by
  have he : (fun u => ny x u-1) =ᶠ[𝓝 b] deriv (fun u => smoothAbs u x) := by
    filter_upwards [Ioi_mem_nhds hb] with u hu
    exact (smooth_b hu x).deriv.symm
  have hp := N_pos x hb
  refine HasDerivAt.congr_of_eventuallyEq ?_ he.symm
  refine (((hasDerivAt_id' b).fun_div (radius_b hb x) hp.ne').sub_const 1).congr_deriv ?_
  rw [ny]
  field_simp
  nlinarith only [N_sq x b]

theorem width_derivatives (hb : 0 < b) (x : ℝ) :
    |deriv (fun u => smoothAbs u x) b| ≤ 1 ∧
    deriv (deriv (fun u => smoothAbs u x)) b = x^2/(x^2+b^2)^(3/2:ℝ) ∧
    deriv (deriv (fun u => smoothAbs u x)) b ≤ 1/b := by
  rw [(smooth_bb hb x).deriv,(smooth_b hb x).deriv,width_radius hb]
  refine ⟨abs_le.mpr ⟨by linarith [ny_nn x hb.le],by linarith [(abs_le.mp (ny_le x b)).2]⟩,
    rfl,?_⟩
  rw [← width_radius hb]
  have hp := N_pos x hb
  have hm := (le_abs_self b).trans (abs_N₂ x b)
  rw [div_le_div_iff₀ (by positivity) hb,one_mul,pow_succ (N x b) 2,N_sq]
  exact mul_le_mul (by nlinarith) hm hb.le (by positivity)

end Details

end Manuscript

#print axioms Manuscript.Details.radius_b
#print axioms Manuscript.Details.smooth_b
#print axioms Manuscript.Details.smooth_bb
#print axioms Manuscript.Details.width_derivatives

