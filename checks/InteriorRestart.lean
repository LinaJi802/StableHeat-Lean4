import checks.PointRatio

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

namespace Evolution
variable (U : Evolution a L f u) (S : Setup a L) (hf : Initial f)
include U

lemma within_free : Within (datum f) u :=
  ⟨U.meas,fun _ _ => U.nn _,fun _ _ => U.bound _⟩

lemma mild : Evolves (datum f) (fun t x => -(coeff a L t x * u t x)) u := by
  intro t _ x
  rw [U.formula]
  simp only [datum,J,back,source,linearSource,coeff,P,integral_neg,sub_eq_add_neg]

include S hf
lemma forcing_field : SPDE.Field (source a L u) :=
  Mix.source_field S.ha.1 S.field (U.field S hf.data hf.cont) (fun t x => (S.positive t x).le)

lemma regular (hs : 0 < s) : ∃ g, RegularStart (u s) g :=
  Mix.smooth_start hf.data.toBB hs (U.forcing_field S hf) (U.formula s)
    ⟨(U.field S hf.data hf.cont).bb s,U.nn s⟩

lemma restart (hs : 0 < s) (t : ℝ) :
    resetTime s u t = fun x => P t (u s) x - J (resetTime s (source a L u)) t x := by
  obtain ⟨c,hc⟩ := S.clip hf.data
  have h := Mix.source_restart hc.free (hc.control U.within_free) (k_rate hc.pos) U.mild hs
  rcases le_total 0 t with ht|ht
  · simpa only [Mix.resetTime_zero,resetTime,source,linearSource,coeff,neg_neg,
      le_refl,max_eq_right,zero_add] using! funext (h t ht)
  simp [resetTime,max_eq_right ht,P_nonpos ht,J,Ioc_eq_empty_of_le ht]

lemma shifted (hs : 0 < s) :
    ∃ g, SmoothStart (resetTime s u) (resetTime s (source a L u)) g := by
  obtain ⟨g,hg⟩ := U.regular S hf hs
  refine ⟨g,reset_field (U.field S hf.data hf.cont) s,reset_field (U.forcing_field S hf) s,
    ?_,fun t => ?_⟩
  · rwa [Mix.resetTime_zero]
  rw [Mix.resetTime_zero]
  exact U.restart S hf hs t

end Evolution

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Evolution.within_free
#print axioms Manuscript.LinearEstimate.Evolution.mild
#print axioms Manuscript.LinearEstimate.Evolution.forcing_field
#print axioms Manuscript.LinearEstimate.Evolution.regular
#print axioms Manuscript.LinearEstimate.Evolution.restart
#print axioms Manuscript.LinearEstimate.Evolution.shifted

