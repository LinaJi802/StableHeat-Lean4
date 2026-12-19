import checks.ComparisonFlow
import checks.LogGauge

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

lemma interior_curve {y : ℝ → ℝ} {dy dt : ℝ}
    (hl : 0 < l) (hy : HasDerivAt y dy l)
    (ht : HasDerivAt (fun r => u r (y l)) dt (exp l-1))
    (hd : ∀ r > 0, Differentiable ℝ (u r))
    (hc : ContinuousAt (fun z : ℝ × ℝ => deriv (u z.1) z.2) (exp l-1,y l)) :
    HasDerivAt (fun r => flow u (exp r) (y r))
      (dt * exp l + deriv (flow u (exp l)) (y l)*dy) l := by
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hl)
  let s := fun r => max (exp r-1) ((exp l-1)/2)
  have he : s =ᶠ[𝓝 l] fun r => exp r-1 := by
    filter_upwards [(Real.continuous_exp.continuousAt.sub continuousAt_const).eventually
      (lt_mem_nhds (half_lt_self hp))] with r hr
    exact max_eq_left hr.le
  have hs := ((Real.hasDerivAt_exp l).sub_const 1).congr_of_eventuallyEq he
  have hm := he.eq_of_nhds
  have ht' : HasDerivAt (fun r => u r (y l)) dt (s l) := hm.symm ▸ ht
  have hc' : ContinuousAt (fun z : ℝ × ℝ => deriv (u z.1) z.2) (s l,y l) := hm.symm ▸ hc
  have h := Details.curve_rule (u:=u) hs hy ht'
    (fun r => hd _ ((half_pos hp).trans_le (le_max_right _ _))) hc'
  rw [hm] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [he] with r hr
  rw [flow,hr]

theorem Evolution.orbit (U : Evolution a L f u) (S : Setup a L)
    (hf : Initial f) (hl : 0 < l) (x) :
    let t := exp l
    let y := √t*x
    HasDerivAt (fun r => flow u (exp r) (√(exp r)*x))
      ((1/2*SPDE.lap (flow u t) y - Linear.kill a L t y * flow u t y) * t +
       deriv (flow u t) y*(y/2)) l := by
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hl)
  have hh := (U.classical S hf).dt _ hp (√(exp l)*x)
  have he : source a L u (exp l-1) (√(exp l)*x) =
      Linear.kill a L (exp l) (√(exp l)*x) * flow u (exp l) (√(exp l)*x) := by
    have hc := coeff_eq hp.le a L (√(exp l)*x)
    rw [sub_add_cancel] at hc
    rw [← hc]
    rfl
  rw [he,← sub_eq_add_neg] at hh
  exact interior_curve hl (Mix.log_root l x) hh (U.classical S hf).dx (U.gradient S hf hp _)

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.interior_curve
#print axioms Manuscript.LinearEstimate.Evolution.orbit

