import checks.InteriorRestart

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

open StableHeat.Mix (linearSlope control_mul control_const control_add)
variable {U V : SpaceTime}

lemma guarded (ha : 1 < a) (hu : SPDE.Field u) (hv : SPDE.Field v)
    (hd : SpatialDerivative u U) (he : SpatialDerivative v V)
    (hp : ∀ t x, 0 < u t x) (hb : Controlled (fun t x => v t x / u t x * U t x)) :
    SpatialDerivative (linearSource a u v) (linearSlope a u v U V) := by
  have hh := hu.power (sub_nonneg.mpr ha.le) (fun t x => (hp t x).le)
  refine ⟨fun t x => Mix.linear_deriv hd he (hp t x) _,?_,fun x => ?_⟩
  · have hr : Controlled (fun t x => (a-1) * (v t x / u t x) * U t x) := by
      simp_rw [mul_assoc]
      exact control_mul (control_const _) hb
    exact control_mul (control_mul (control_const _) (control hh)) (control_add hr he.bound)
  exact (continuous_const.mul (hh.time x)).mul
    (((continuous_const.mul ((hv.time x).div (hu.time x) (fun t => (hp t x).ne'))).mul
      (hd.time x)).add (he.time x))

theorem Evolution.source_derivative (E : Evolution a L f u) (S : Setup a L)
    (hf : Initial f) (hs : 0 < s) :
    ∃ G, SpatialDerivative (resetTime s (source a L u)) G := by
  obtain ⟨g,hg⟩ := E.shifted S hf hs
  obtain ⟨k,hk⟩ := S.derivative
  exact ⟨_,guarded S.ha.1 (reset_field S.field s) hg.field (reset_derivative hk hs)
    hg.dx (fun _ => S.positive _) (reset_control (E.contact S hf hk) hs)⟩

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.guarded
#print axioms Manuscript.LinearEstimate.Evolution.source_derivative

