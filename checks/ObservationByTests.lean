import checks.SampledSolution
import checks.IndependenceByTests

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {Q : Measure Δ} {ℱ : Filtration ℝ m} {ℋ : Filtration ℝ m'}
  {a c T ε : ℝ} {φ : ℝ → ℝ} {μ : SPDE.State} {δ : ℕ → ℝ}
  {N : Noise a P ℱ} {F : Ω → Lone T} {R : Rain a Q ℋ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → Lone T} {Y : E → Measure StableHeat.Mark}
  {l : ℕ}
variable [IsProbabilityMeasure Q]
variable {U : ℕ → SPDE.Density Ω} {A : ∀ n : ℕ, Ω → Lone n} {i j : ℕ} {B : ∀ n : ℕ, E → Lone n}

variable [HasOuterApproxClosed E]

theorem LimitSamples.independent_by_tests (h : LimitSamples R μ δ ρs ρ B Y)
    (ha : a ∈ Ioo (1:ℝ) 2) (s) (hs : 0 ≤ s) :
    splitAtTime s (ρ : Measure E) (views s B) Y := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let := TopologicalSpace.metrizableSpaceMetric SequenceFields
  exact h.marks.split_by_tests h.converge (h.marks.marginal h.converge h.shared) hs
    (views_cont s h.field_cont) (h.split ha hs)

/-- Any joint limit with the given marginals before the limit supports a solution
    after completing the joint, right-continuous filtration. -/
theorem LimitSamples.solution_by_tests (h : LimitSamples R μ δ ρs ρ B Y)
    (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ (𝒢 : Filtration ℝ (inferInstance : MeasurableSpace (Aug (ρ : Measure E))))
      (Z : Noise a (ρ : Measure E).completion 𝒢)
      (X : SPDE.Path (Aug (ρ : Measure E))) (u : SPDE.Density (Aug (ρ : Measure E))),
      Z.N = Y ∘ forget (ρ : Measure E) ∧
      (∀ i, Represents (ρ : Measure E).completion u (B i ∘ forget (ρ : Measure E))) ∧
      FullField Z μ u ∧ SPDE.Solution Z μ X u := by
  have hm := fun i => (h.field_cont i).measurable
  have hy := h.marks.measurable
  have hl := h.marks.marginal h.converge h.shared
  let Z := observed_noise hm hy hl (h.independent_by_tests ha)
  have hh : HorizonLaws R μ δ (fun i => B i ∘ forget (ρ : Measure E)) Z ρs ρ B Y :=
    ⟨h.cutoff_pos,h.cutoff_limit,fun i => (hm i).comp (mforget _),
      h.field_cont,h.marks,h.converge,h.before,observed_law hm hy hl (h.independent_by_tests ha)⟩
  obtain ⟨X,u,hr,hf,hs⟩ := hh.solution ha (observed_fields hm hy _)
  exact ⟨_,Z,X,u,rfl,hr,hf,hs⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitSamples.independent_by_tests
#print axioms Manuscript.Mesh.LimitSamples.solution_by_tests

