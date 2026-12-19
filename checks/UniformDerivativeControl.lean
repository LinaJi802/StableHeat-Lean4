import checks.JointParameterLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}
variable {C M : ℝ} {U V F₀ G₀ : SpaceTime}
open Shooting
variable {b l r : ℝ}

def weightedSlope (a x : ℝ) := exp (x^2/2) * deriv (StableHeat.F a) x
def slopeSource (a x : ℝ) :=
  2*exp (x^2/2)*StableHeat.F a x*(StableHeat.F a x^(a-1) - p a)

lemma actual_positive (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) : 0 < StableHeat.F a x := by
  rw [F_eq ha]
  exact (canonical a ha).pos _

lemma flat_at_zero (ha : a ∈ Ioo (1:ℝ) 2) : weightedSlope a 0 = 0 := by
  rw [weightedSlope,F_eq ha,((canonical a ha).dF 0).deriv,(canonical a ha).flat,mul_zero]

lemma source_exponent {A : SpaceTime} (x : ℝ)
    (h : ContinuousAt (uncurry A) (a,x)) (hp : 0 < A a x) :
    ContinuousAt (fun z : ℝ × ℝ => A z.1 z.2 ^ (z.1 - 1)) (a,x) :=
  ContinuousAt.rpow (f := uncurry A) (g := fun z => z.1 - 1) h
    (continuousAt_fst.sub (continuousAt_const (y := (1:ℝ)))) (.inl hp.ne')

lemma source_factor (a x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => 2 * exp (z.2^2/2)) (a,x) := by fun_prop

lemma source_exponent_p (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => p z.1) (a,x) :=
  by unfold p; fun_prop (disch := exact (sub_pos.mpr ha.1).ne')

lemma slope_joint_aux {A : SpaceTime} (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ)
    (h : ContinuousAt (uncurry A) (a,x)) (hp : 0 < A a x) :
    ContinuousAt (fun z : ℝ × ℝ => 2*exp (z.2^2/2)*A z.1 z.2*
      (A z.1 z.2^(z.1-1) - p z.1)) (a,x) :=
  ((source_factor a x).mul h).mul ((source_exponent x h hp).sub (source_exponent_p ha x))

lemma slope_joint (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    ContinuousAt (uncurry slopeSource) (a,x) :=
  slope_joint_aux (A := StableHeat.F) ha x (actual_F_joint ha x) (actual_positive ha x)

lemma slopes_by_sources (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2)
    (hR : 0 ≤ R) (hε : 0 < ε)
    (he : ∀ t ∈ Icc (-R) R, dist (slopeSource a t) (slopeSource b t) < ε)
    (hx : x ∈ Icc (-R) R) : dist (deriv (StableHeat.F a) x) (deriv (StableHeat.F b) x) ≤ ε := by
  let H := fun t => weightedSlope a t - weightedSlope b t
  have hd (y : ℝ) : HasDerivAt H (slopeSource a y - slopeSource b y) y :=
    (limit_derivative ha y).sub (limit_derivative hb y)
  have hi := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => show ‖slopeSource a y - slopeSource b y‖ ≤ ε by
      rw [← dist_eq_norm]; exact (he y hy).le)
    (show (0:ℝ) ∈ Icc (-R) R from ⟨neg_nonpos.mpr hR,hR⟩) hx
  have h₀ : H 0 = 0 := by simp [H,flat_at_zero ha,flat_at_zero hb]
  rw [h₀,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hi
  have hx' : |x| ≤ exp (x^2/2) := by
    refine le_trans ?_ (add_one_le_exp (x^2/2))
    nlinarith [sq_abs x,sq_nonneg (|x|-1)]
  unfold H weightedSlope at hi
  rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _)] at hi
  rw [Real.dist_eq]
  apply le_of_mul_le_mul_left _ (exp_pos (x^2/2))
  exact hi.trans ((mul_le_mul_of_nonneg_left hx' hε.le).trans_eq (mul_comm _ _))

end Details

end Manuscript

#print axioms Manuscript.Details.weightedSlope
#print axioms Manuscript.Details.slopeSource
#print axioms Manuscript.Details.actual_positive
#print axioms Manuscript.Details.flat_at_zero
#print axioms Manuscript.Details.slope_joint
#print axioms Manuscript.Details.slopes_by_sources

