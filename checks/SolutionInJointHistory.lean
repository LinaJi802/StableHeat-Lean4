import checks.SampledSolution

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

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


/-- The larger filtration need only contain the recorded histories and
keep the future increments of this coordinate independent of them. -/
theorem LimitSamples.in_joint_history (h : LimitSamples R μ δ ρs ρ B Y)
    (ha : a ∈ Ioo (1:ℝ) 2)
    (𝒢 : Filtration ℝ (inferInstance : MeasurableSpace E))
    (hm : ∀ s ≥ 0, Measurable[𝒢 s] (historyAt s B Y))
    (hi : ∀ s ≥ 0, Indep (𝒢 s) (future s Y) (ρ : Measure E)) :
    ∃ (Z : Noise a (ρ : Measure E).completion (augment (ρ : Measure E) 𝒢.rightCont))
      (X : SPDE.Path (Aug (ρ : Measure E))) (u : SPDE.Density (Aug (ρ : Measure E))),
      Z.N = Y ∘ forget (ρ : Measure E) ∧
      (∀ i, Represents (ρ : Measure E).completion u (B i ∘ forget (ρ : Measure E))) ∧
      FullField Z μ u ∧ SPDE.Solution Z μ X u := by
  let L := (ρ : Measure E)
  have hb := fun i => (h.field_cont i).measurable
  have hy := h.marks.measurable
  have hl := h.marks.marginal h.converge h.shared
  let Z := (rainOfSplit hy hl (fun t ht => (hm t ht).snd) hi).toNoise
  have he : L.map (record B Y) =
      L.completion.map (record (fun i => B i ∘ forget L) Z.N) := by
    change L.map (record B Y) = L.completion.map (record B Y ∘ forget L)
    rw [← Measure.map_map (record_meas hb hy) (mforget L),(completion_preserves L).map_eq]
  have hh : HorizonLaws R μ δ (fun i => B i ∘ forget L) Z ρs ρ B Y :=
    ⟨h.cutoff_pos,h.cutoff_limit,fun i => (hb i).comp (mforget _),
      h.field_cont,h.marks,h.converge,h.before,he⟩
  have hp (i) : PastField (augment L 𝒢.rightCont) (B i ∘ forget L) := by
    intro s hs
    have hv := (measurable_pi_apply i).comp (hm s hs).fst
    exact (hv.mono (𝒢.le_rightCont s) le_rfl).comp (augment_adapted L 𝒢.rightCont s)
  obtain ⟨X,u,hr,hf,hs⟩ := hh.solution ha hp
  exact ⟨Z,X,u,rfl,hr,hf,hs⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitSamples.in_joint_history

