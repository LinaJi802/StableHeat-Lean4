import checks.ScoreBounds

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma phi_along (x e j t : ℝ) (hu : 0 < A+t*j) :
    HasDerivAt (fun r => q.φ (x+r*e) (A+r*j)) (q.grad (x+t*e) (A+t*j) e j) t := by
  have hx := ((hasDerivAt_id' t).mul_const e).const_add x
  have hw := ((hasDerivAt_id' t).mul_const j).const_add A
  have hg := (true_gradient q (x+t*e) hu)
  have hh := hg.1.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hw)
  rw [hg.2,one_mul,one_mul] at hh
  exact hh

lemma grad_along (x : ℝ) (hA : 0 < A) (he : |e| ≤ j) (ht : 0 ≤ t) :
    q.grad (x+t*e) (A+t*j) e j - q.grad x A e j ≤ 8/q.σ A * t * j^2 := by
  have hj := (abs_nonneg _).trans he
  have hw := le_add_of_nonneg_right (mul_nonneg ht hj) (a := A)
  have hb := gradient_upper q (y := x+t*e) x hA hw
  have hl := ContinuousLinearMap.le_of_opNorm_le _ hb (e,j)
  change ‖fderiv ℝ (Phi q) (x+t*e,A+t*j) (e,j)-fderiv ℝ (Phi q) (x,A) (e,j)‖ ≤ _ at hl
  rw [(true_gradient q (x+t*e) (hA.trans_le hw)).2,(true_gradient q x hA).2,
    Real.norm_eq_abs] at hl
  refine (le_abs_self _).trans (hl.trans_eq ?_)
  have hl' : (x+t*e,A+t*j) - (x,A) = t • (e,j) := by ext <;> simp
  have hn : ‖(e,j)‖ = j := by
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hj,max_eq_right he]
  rw [hl', norm_smul, Real.norm_eq_abs,abs_of_nonneg ht,hn]; ring

end Details

end Manuscript

#print axioms Manuscript.Details.phi_along
#print axioms Manuscript.Details.grad_along

