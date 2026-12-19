import checks.MeanBorelLimit
import checks.UniformResponse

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

theorem mean_borel_set (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data φ) (hs : 0 ≤ s) (hst : s ≤ t) (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, eval (X t ω) φ ∂P) =
      ∫ ω in A, eval (X s ω) (Heat.P (t-s) φ) ∂P := by
  refine Data.induction (R := fun f => (∫ ω in A, eval (X t ω) f ∂P) =
    ∫ ω in A, eval (X s ω) (Heat.P (t-s) f) ∂P) ?_ ?_ hg
  · exact fun _ hf hc => mean_before_borel h ha hf hc hs hst hA
  · intro w ψ B hw _ hb hl ih
    have h₁ := mean_eval_limit h (hs.trans hst) A hw hb hl
    have h₂ := mean_eval_limit h hs A (fun n => (hw n).propagate (t-s))
      (fun n => P_bound (hb n) (t-s)) (heat_eval_limit hw hb hl (t-s))
    exact tendsto_nhds_unique (h₁.congr' (.of_forall ih)) h₂

end Details

end Manuscript

#print axioms Manuscript.Details.mean_borel_set

