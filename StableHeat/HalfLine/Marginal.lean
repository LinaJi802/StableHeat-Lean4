import StableHeat.HalfLine.Main

/-! Proposition 2.2 stated directly for the nonnegative-time processes. The two filtered spaces may differ. -/
noncomputable section
namespace StableHeat.HalfLine
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

open Heat (Data functionV)
variable [IsProbabilityMeasure P] {R : Rain a P 𝓖} {μ : State} {X : Process Ω} {u : SpaceDensity Ω}
  {Ω' : Type*} [m' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {𝓖' : Filtration ℝ≥0 m'} {R' : Rain a P' 𝓖'} {Y : Process Ω'} {v : SpaceDensity Ω'}

namespace Solves
variable (h : Solves R μ X u)
include h

omit [IsProbabilityMeasure P] in
lemma sample_meas : Measurable (fun w t => X t w) :=
  Measurable.of_eval fun t => (h.adapted t).mono (𝓖.le _) le_rfl

theorem same_law (k : Solves R' μ Y v) (ha : a ∈ Ioo (1:ℝ) 2) :
    P.map (fun w t => X t w) = P'.map (fun w t => Y t w) := by
  have H := (h.extend.solution ha).same_law (k.extend.solution ha) ha
  unfold samples at H
  simpa only [Real.toNNReal_coe] using H

theorem marginal (ha : a ∈ Ioo (1:ℝ) 2) {r T : ℝ≥0} (ht : r ≤ T)
    {g : ℝ → ℝ} (hg : Data g) :
    P[(fun w => exp (-eval (X T w) g)) | 𝓖 r] =ᵐ[P]
      (fun w => exp (-eval (X r w) (functionV a g (T-r)))) ∧
    P[(fun w => eval (X T w) g) | 𝓖 r] =ᵐ[P]
      (fun w => eval (X r w) (Heat.P (T-r) g)) := by
  have h₁ := (h.extend.solution ha).conditional_laplace ha hg r.coe_nonneg (show (r:ℝ) ≤ T from ht)
  have h₂ := (h.extend.solution ha).conditional_mean ha hg r.coe_nonneg (show (r:ℝ) ≤ T from ht)
  have H : extendTime 𝓖 r = 𝓖 r := by rw [extend_apply,Real.toNNReal_coe]
  simpa only [transform,Real.toNNReal_coe,H] using And.intro h₁ h₂

theorem marginal_log (ha : a ∈ Ioo (1:ℝ) 2) (T : ℝ≥0)
    {g : ℝ → ℝ} (hg : Data g) :
    -log (∫ w, exp (-eval (X T w) g) ∂P) = eval μ (functionV a g T) := by
  have h₁ := (h.extend.solution ha).laplace ha hg T.coe_nonneg
  simp only [transform,Real.toNNReal_coe] at h₁
  rw [h₁,log_exp,neg_neg]

end Solves

theorem point_log (ha : a ∈ Ioo (1:ℝ) 2) (T : ℝ≥0) {x : ℝ}
    {g : ℝ → ℝ} (hg : Data g) (h : Solves R (Cut.atom x) X u) :
    functionV a g T x = -log (∫ w, exp (-eval (X T w) g) ∂P) := by
  rw [h.marginal_log ha T hg,Cut.eval_atom]

end StableHeat.HalfLine

