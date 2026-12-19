import checks.ConditionalError

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

theorem both_limits (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hst : s ≤ t) (hp : Data φ)
    {w : ℕ → ℝ → ℝ} (hw : ∀ n, Data (w n))
    (hl : Tendsto (fun n => ∫ x, |φ x - w n x| ∂evolved μ t) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |(P[(fun v => transform φ (X t v)) | ℱ s]) ω -
      (P[(fun v => transform (w n) (X t v)) | ℱ s]) ω| ∂P) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, |transform (functionV a φ (t-s)) (X s ω) -
      transform (functionV a (w n) (t-s)) (X s ω)| ∂P) atTop (𝓝 0) :=
  ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => transform_conditional_error h ha s (hs.trans hst) hp (hw n)),
   tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => evolved_transform_error h ha hs hst hp (hw n))⟩

end Details

end Manuscript

#print axioms Manuscript.Details.both_limits

