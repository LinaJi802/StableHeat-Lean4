import checks.LinearByEnergy
import checks.VariationGradient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)
open StableHeat.SPDE (Field)

lemma interior (hf : BB f) (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => P z.1 f z.2) (t,x) := by
  have hp := half_pos ht
  have hc := ((P_continuous (hf.propagate (t/2)) (continuous_iff_continuousAt.mpr
    (fun y => ((heat_gradient hf hp).1 y).continuousAt)) (t/2))).continuousAt (x := (t,x))
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (half_lt_self ht))] with z hz
  rw [semigroup hf (sub_nonneg.mpr hz.le) hp.le,sub_add_cancel]

def truncated (u : SpaceTime) (z : ℝ × ℝ) :=
  (Ioc 0 z.1).indicator (back u z.1 z.2)

lemma truncated_cont (hu : Controlled u) (z : ℝ × ℝ) (hs : s ≠ z.1) :
    ContinuousAt (fun w => truncated u w s) z := by
  by_cases hp : 0 < s
  · rcases hs.lt_or_gt with h|h
    · have hc := (interior (hu.bb s) (sub_pos.mpr h) z.2).comp_of_eq
        (show ContinuousAt (fun w : ℝ × ℝ => (w.1-s,w.2)) z by fun_prop) rfl
      apply hc.congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with w hw
      exact indicator_of_mem (show s ∈ Ioc 0 w.1 from ⟨hp,hw.le⟩) _
    apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with w hw
    exact indicator_of_notMem (show s ∉ Ioc 0 w.1 from fun hs => (not_le.mpr hw) hs.2) _
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  exact Eventually.of_forall fun w =>
    indicator_of_notMem (show s ∉ Ioc 0 w.1 from fun hs => hp hs.1) _

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.interior
#print axioms Manuscript.LinearEstimate.truncated
#print axioms Manuscript.LinearEstimate.truncated_cont

