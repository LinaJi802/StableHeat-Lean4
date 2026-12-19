import checks.IterateConditional
import StableHeat.HalfLine.Marginal

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Poisson SPDE HalfLine
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

open Heat (Data functionV)
variable [IsProbabilityMeasure P] {R : Rain a P 𝓖} {μ : State} {X : Process Ω} {u : SpaceDensity Ω}
  {Ω' : Type*} [m' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {𝓖' : Filtration ℝ≥0 m'} {R' : Rain a P' 𝓖'} {Y : Process Ω'} {v : SpaceDensity Ω'}

variable (h : Solves R μ X u)
include h

theorem via_same_law (k : Solves R' μ Y v) (ha : a ∈ Ioo (1:ℝ) 2) :
    P.map (fun w t => X t w) = P'.map (fun w t => Y t w) := by
  have H := smooth_same_law (h.extend.solution ha) (k.extend.solution ha) ha
  unfold samples at H
  simpa only [Real.toNNReal_coe] using H

theorem via_marginal (ha : a ∈ Ioo (1:ℝ) 2) {r T : ℝ≥0} (ht : r ≤ T)
    {g : ℝ → ℝ} (hg : Data g) :
    P[(fun w => exp (-eval (X T w) g)) | 𝓖 r] =ᵐ[P]
      (fun w => exp (-eval (X r w) (functionV a g (T-r)))) ∧
    P[(fun w => eval (X T w) g) | 𝓖 r] =ᵐ[P]
      (fun w => eval (X r w) (Heat.P (T-r) g)) := by
  have h₁ := laplace_via_smooth (h.extend.solution ha) ha hg r.coe_nonneg (show (r:ℝ) ≤ T from ht)
  have h₂ := conditional_mean_first (h.extend.solution ha) ha hg r.coe_nonneg (show (r:ℝ) ≤ T from ht)
  have H : extendTime 𝓖 r = 𝓖 r := by rw [extend_apply,Real.toNNReal_coe]
  simpa only [transform,Real.toNNReal_coe,H] using And.intro h₁ h₂

end Details

end Manuscript

#print axioms Manuscript.Details.via_same_law
#print axioms Manuscript.Details.via_marginal

