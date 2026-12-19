import checks.LogFlow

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

def conjugated (a : ℝ) (u : SpaceTime) (l) :=
  Details.conjugate (rescaled a (flow u) (exp l))

lemma as_gauge (a : ℝ) (u : SpaceTime) (l) :
    conjugated a u l = Mix.gauge a 1 (exp l) (flow u (exp l)) := by
  ext x
  simp only [conjugated,Details.conjugate,rescaled,Mix.gauge,Mix.magnify,Mix.pulse,one_rpow]
  ring

lemma Setup.log_shift (S : Setup a L) (ht : 0 < t) (x) :
    Details.perturbation a (L*t^γ a) x =
      W a x - t * Linear.kill a L t (√t*x) := by
  have hh := scaled_error S.ha S.hL.le ht (√t*x)
  rw [mul_div_cancel_left₀ _ (sqrt_pos_of_pos ht).ne',eq_div_iff ht.ne',
    sub_mul,div_mul_cancel₀ _ ht.ne',mul_comm _ t] at hh
  exact hh.symm

/-- Generator for the equality solution, including the time-dependent correction. -/
theorem Evolution.generator (U : Evolution a L f u) (S : Setup a L)
    (hf : Initial f) (hl : 0 < l) (x) :
    HasDerivAt (fun r => conjugated a u r x)
      ((1/(a-1)-1/2)*conjugated a u l x - Details.killed a (conjugated a u l) x +
        Details.perturbation a (L*(exp l)^γ a) x * conjugated a u l x) l := by
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hl)
  have hc := U.classical S hf
  have hx : Differentiable ℝ (flow u (exp l)) := hc.dx _ hp
  have hy : Differentiable ℝ (deriv (flow u (exp l))) := hc.dxx _ hp
  simp_rw [as_gauge]
  rw [Details.killed,Mix.gauge_generator hx hy _ _ _ (exp_pos l),
    S.log_shift (exp_pos _)]
  apply ((Mix.magnify_log a 1 x l).mul (U.orbit S hf hl x)).congr_deriv
  unfold Mix.gauge p
  ring

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.conjugated
#print axioms Manuscript.LinearEstimate.as_gauge
#print axioms Manuscript.LinearEstimate.Setup.log_shift
#print axioms Manuscript.LinearEstimate.Evolution.generator

