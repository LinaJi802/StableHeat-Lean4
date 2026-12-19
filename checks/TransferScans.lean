import StableHeat.Recode.Regular
import checks.RecoverFirst

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
namespace FindMark
variable {D F : Set Mark} {m : Measure Mark} {p q : Mark}
open Joint Counting
variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ ms} {R : Counting.Rain a P ℱ}
  {X Y : SPDE.Path Ω} {v₁ v₂ : SPDE.Density Ω} {f : ℝ → ℝ}

omit ms [IsProbabilityMeasure P] in
lemma output_eq {w : Ω} (hs : 0 ≤ s) (ht : s ≤ t)
    (he : ∀ r ≥ 0, X r w = Y r w) (f : ℝ → ℝ) :
    output X f s t w = output Y f s t w := by
  rw [output,output,he t (hs.trans ht),he s hs]
  unfold drift
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact congrArg (fun m => SPDE.eval m (lap f)) (he r (hs.trans hr.1.le))

lemma transfer_integral (hs : 0 ≤ s) (ht : s ≤ t) {b : Prop}
    (h : IsIntegral R.toNoise b s t (cutInput a d v₁ f s t) (output X f s t))
    (he : ∀ᵐ w ∂P, (∀ r ≥ 0, X r w = Y r w) ∧ ∀ r x, v₁ r w x = v₂ r w x) :
    IsIntegral R.toNoise b s t (cutInput a d v₂ f s t) (output Y f s t) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.H,H.Y,H.V,H.simple,?_,H.fieldDom,?_,H.dom⟩⟩
  · filter_upwards [H.fieldLimit,Measure.quasiMeasurePreserving_fst.ae he] with z hz hu
    simpa only [cutInput,hu.2] using hz
  · filter_upwards [H.limit,he] with w hw hi
    rw [← output_eq hs ht hi.1]
    exact hw

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.output_eq
#print axioms Manuscript.Details.FindMark.transfer_integral

