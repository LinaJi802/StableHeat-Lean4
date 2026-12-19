import checks.GuardedDerivative
import checks.ClassicalVariation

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

open StableHeat.Mix (reset_exact spatialSlope)
namespace Evolution
variable (U : Evolution a L f u) (S : Setup a L) (hf : Initial f)
include U S hf

theorem classical : Pointwise u (fun r x => -source a L u r x) := by
  refine ⟨fun _ _ _ => (U.cont S hf.data hf.cont).continuousAt,?_,?_,?_⟩
  · intro t ht x
    obtain ⟨g,hg⟩ := U.regular S hf ht
    exact (hg.dx x).differentiableAt
  · intro t ht x
    have hs := half_pos ht
    have he := half_lt_self ht
    obtain ⟨g,hg⟩ := U.shifted S hf hs
    obtain ⟨G,hG⟩ := U.source_derivative S hf hs
    have hd := (hg.second hG (sub_pos.mpr he) x).differentiableAt
    rw [← show deriv (resetTime (t/2) u (t-t/2)) =
      spatialSlope g (resetTime (t/2) (source a L u)) (t-t/2) from
        funext fun z => (hg.dx.dx _ z).deriv,reset_exact he] at hd
    exact hd
  intro t ht x
  have hs := half_pos ht
  have he := half_lt_self ht
  obtain ⟨g,hg⟩ := U.shifted S hf hs
  obtain ⟨G,hG⟩ := U.source_derivative S hf hs
  have hd := (hg.positive_time hG (sub_pos.mpr he) x).comp t
    ((hasDerivAt_id' t).sub_const (t/2))
  rw [mul_one,reset_exact he,reset_exact he,sub_eq_add_neg] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds he] with r hr
  exact congrFun (reset_exact hr _).symm x

theorem gradient (ht : 0 < t) (x) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (u z.1) z.2) (t,x) := by
  have hs := half_pos ht
  have he := half_lt_self ht
  obtain ⟨g,hg⟩ := U.shifted S hf hs
  obtain ⟨G,hG⟩ := U.source_derivative S hf hs
  have h := hg.gradient hG (sub_pos.mpr he) x
  refine (h.comp (f := fun z : ℝ × ℝ => (z.1-t/2,z.2)) (x := (t,x))
    (by fun_prop)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds he)] with z hz
  simp only [Function.comp_apply,reset_exact hz]

end Evolution

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Evolution.classical
#print axioms Manuscript.LinearEstimate.Evolution.gradient

