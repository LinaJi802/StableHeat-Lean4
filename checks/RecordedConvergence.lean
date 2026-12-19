import checks.RecordedEquationLaw
import checks.LawByCompactness

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat Cutoff Details.FindMark
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {a d : ℝ} {μ η : State} {F : Set Mark}


open scoped StableHeat.Joint

lemma record_L1 (N : HalfLine.Rain a P 𝓕) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (hf : MeasurableSet F) (hF : intensity a F < ∞) (μ T) :
    Statement.densityL1 (Statement.cutoffDensity N μ d) T =ᵐ[P]
      Statement.densityL1 ((recordBuild a hf).field N.N μ d) T := by
  filter_upwards [count_agreement N.extend ha hd hf hF μ] with w hw
  exact congrArg (Joint.pack T) (funext fun z => hw.2 z.1.toNNReal z.2)

variable {Δ : Type*} [m' : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {𝓖 : Filtration ℝ≥0 m'} {M : HalfLine.Rain a Q 𝓖} {Y : HalfLine.Process Δ}
  {v : HalfLine.SpaceDensity Δ}

theorem record_convergence (N : HalfLine.Rain a P 𝓕) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : MeasurableSet F) (hF : intensity a F < ∞)
    (hv : HalfLine.WeakEquation M μ Y v) (T : ℝ) :
    TendstoInDistribution (Ω := fun _ : ℝ => Ω) (m := fun _ => m)
      (fun d => Statement.densityL1 ((recordBuild a hf).field N.N μ d) T)
      (𝓝[>] 0) (Statement.densityL1 v T) (fun _ => P) Q := by
  have he := Mesh.compact_cutoff N ha hv T
  refine ⟨fun d => (Statement.densityL1_measurable (record_predictable N μ d hf) T).aemeasurable,
    he.aemeasurable_limit,he.tendsto.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr (record_L1 N ha hd hf hF μ T))

end Manuscript

#print axioms Manuscript.record_L1
#print axioms Manuscript.record_convergence

