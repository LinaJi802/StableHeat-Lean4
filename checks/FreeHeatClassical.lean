import checks.FreeHeatDerivative

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
def curvatureAt (f : ℝ → ℝ) (t : ℝ) :=
  gradient (t/2) (gradient (t/2) f)

lemma free_xx (hf : BB f) (ht : 0 < t) (x) :
    HasDerivAt (gradient t f) (curvatureAt f t x) x := by
  have hp := half_pos ht
  have hj : gradient t f = P (t/2) (gradient (t/2) f) := by
    ext y
    have h := heat_follow (P_bb hf (t/2)) (gradient_bb hf hp)
      (heat_gradient hf hp).1 (t/2) y
    rw [show P (t/2) (P (t/2) f) = P t f by
      ext z
      rw [semigroup hf hp.le hp.le,add_halves]] at h
    exact ((heat_gradient hf ht).1 y).unique h
  rw [hj]
  exact (heat_gradient (gradient_bb hf hp) hp).1 x

lemma free_t (hf : BB f) (ht : 0 < t) (x) :
    HasDerivAt (fun r => P r f x) (1/2 * curvatureAt f t x) t := by
  have hp := half_pos ht
  have hi := (time_slope (P_bb hf (t/2)) (gradient_bb hf hp)
      (heat_gradient hf hp).1 (sub_pos.mpr (half_lt_self ht)) x).comp t
      ((hasDerivAt_id' t).sub_const (t/2))
  rw [mul_one,show t-t/2 = t/2 by ring] at hi
  apply hi.congr_of_eventuallyEq
  filter_upwards [le_mem_nhds (half_lt_self ht)] with r hr
  dsimp only [Function.comp_apply]
  rw [semigroup hf (sub_nonneg.mpr hr) hp.le,sub_add_cancel]

lemma P_continuous (hf : BB f) (hc : Continuous f) (s : ℝ) :
    Continuous (fun z : ℝ × ℝ => P (z.1-s) f z.2) := by
  obtain ⟨C,h⟩ := hf.bound
  exact continuous_of_dominated (F := fun (z : ℝ × ℝ) y => f (z.2 + √(z.1-s)*y))
    (bound := fun _ => C) (fun z => (hf.integral _ _).aestronglyMeasurable)
    (fun z => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact h _)
    (integrable_const _) (ae_of_all _ fun _ => hc.comp (by fun_prop))

def free_classical (hf : BB f) (hc : Continuous f) (s) :
    ClassicalHeat s (fun t => P (t-s) f) where
  X t := gradient (t-s) f
  XX t := curvatureAt f (t-s)
  T t x := 1/2 * curvatureAt f (t-s) x
  cont := (P_continuous hf hc s).continuousOn
  dx _ ht := (heat_gradient hf (sub_pos.mpr ht)).1
  dxx _ ht := free_xx hf (sub_pos.mpr ht)
  dt t ht x := by
    simpa only [Function.comp_def,mul_one] using!
      (free_t hf (sub_pos.mpr ht) x).comp t ((hasDerivAt_id' t).sub_const s)

lemma free_residual (hf : BB f) (hc : Continuous f) (s t x) :
    (free_classical hf hc s).residual t x = 0 := sub_self _

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.curvatureAt
#print axioms Manuscript.LinearEstimate.free_xx
#print axioms Manuscript.LinearEstimate.free_t
#print axioms Manuscript.LinearEstimate.P_continuous
#print axioms Manuscript.LinearEstimate.free_classical
#print axioms Manuscript.LinearEstimate.free_residual

