import checks.SignedHeat
import StableHeat.Weight.Base

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
open Physical

def radius (x : ℝ) := √(1+x^2)
def direction (x : ℝ) := x / radius x
def curvature (x : ℝ) := x^2/(1+x^2) - 1 / (1+x^2)^(3/2:ℝ)

lemma radius_pos (x) : 0 < radius x := by unfold radius; positivity
lemma radius_sq (x) : radius x ^ 2 = 1+x^2 := Real.sq_sqrt (by positivity)
lemma radius_ge (x) : 1 ≤ radius x := by
  nlinarith only [radius_pos x,radius_sq x,sq_nonneg x]

lemma radius_cube (x) : (1+x^2)^(3/2:ℝ) = radius x ^ 3 := by
  rw [radius,sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma radius_deriv (x) : HasDerivAt radius (direction x) x := by
  have hd : HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add 1
  refine (hd.sqrt (by positivity)).congr_deriv ?_
  unfold direction radius
  have hh : 0 < √(1+x^2) := radius_pos _
  field_simp

lemma direction_deriv (x) : HasDerivAt direction (1/radius x^3) x := by
  have hp := radius_pos x
  refine ((hasDerivAt_id' x).div (radius_deriv x) hp.ne').congr_deriv ?_
  unfold direction
  field_simp
  nlinarith only [radius_sq x]

lemma weight_deriv (x) : HasDerivAt SPDE.ψ (-direction x * SPDE.ψ x) x := by
  refine (radius_deriv x).neg.exp.congr_deriv ?_
  exact mul_comm _ _

theorem weight_second (x) :
    HasDerivAt (deriv SPDE.ψ) (curvature x * SPDE.ψ x) x := by
  rw [show deriv SPDE.ψ = fun z => -direction z * SPDE.ψ z from
    funext fun z => (weight_deriv z).deriv]
  refine ((direction_deriv x).neg.mul (weight_deriv x)).congr_deriv ?_
  simp only [curvature,radius_cube,Pi.neg_apply,direction]
  rw [← radius_sq]
  ring

lemma direction_sq (x) : direction x ^ 2 = x^2/(1+x^2) := by
  rw [direction,div_pow,radius_sq]

lemma direction_le (x) : direction x ^ 2 ≤ 1 := by
  rw [direction_sq]
  exact (div_le_one (by positivity : 0 < 1+x^2)).mpr (le_add_of_nonneg_left zero_le_one)

theorem curvature_bound (x) :
    |deriv (deriv SPDE.ψ) x| = |x^2/(1+x^2) - 1 / (1+x^2)^(3/2:ℝ)| * SPDE.ψ x ∧
    |deriv (deriv SPDE.ψ) x| ≤ SPDE.ψ x := by
  rw [(weight_second x).deriv,abs_mul,abs_of_pos (ψ_pos x)]
  refine ⟨rfl,mul_le_of_le_one_left (ψ_pos x).le ?_⟩
  rw [curvature,radius_cube,← direction_sq]
  have hi := one_le_pow₀ (radius_ge x) (n := 3)
  have hh : 1 / radius x^3 ≤ 1 := one_div_le_one_div_of_le zero_lt_one hi |>.trans_eq (by norm_num)
  have hp := radius_pos x
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (direction x),hh],
    (sub_le_self _ (by positivity)).trans (direction_le x)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.radius_deriv
#print axioms Manuscript.Details.direction_deriv
#print axioms Manuscript.Details.weight_deriv
#print axioms Manuscript.Details.weight_second
#print axioms Manuscript.Details.curvature_bound

