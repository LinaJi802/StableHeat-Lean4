import checks.MergedComparison
import checks.CutLawProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat Cutoff Details.FindMark
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {a d : ℝ} {μ η : State} {F : Set Mark}


/-- One jointly Borel construction. The additional region F is arbitrary. -/
def recordBuild (a : ℝ) {F : Set Mark} (hf : MeasurableSet F) : Construction where
  state := fun d μ m t => byCounts a d F μ t (Cloud.bins a m)
  density := fun d μ m t => beforeCounts a d F μ t (Cloud.bins a m)
  mstate := byCounts_meas a measurable_fst hf measurable_snd.fst
    ((Cloud.mbins a).comp measurable_snd.snd.fst) measurable_snd.snd.snd
  mdensity := beforeCounts_meas a measurable_fst hf measurable_snd.fst
    ((Cloud.mbins a).comp measurable_snd.snd.fst) measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd

omit [IsProbabilityMeasure P] in
lemma record_input (N : HalfLine.Rain a P 𝓕) (μ : State) (d : ℝ)
    (hf : MeasurableSet F) (φ : ℝ → ℝ) (t : ℝ≥0) :
    (fun w p => if p.1 ∈ Ioc 0 (t:ℝ) then
      φ p.2.1 * max ((recordBuild a hf).field N.N μ d p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 - d) 0
      else 0) = Counting.cutInput a d (countField N.extend F μ d) φ 0 t := by
  funext w p
  unfold Cutoff.Construction.field Counting.cutInput
  split
  next hp =>
    rw [Real.coe_toNNReal _ hp.1.le]
    rfl
  rfl

lemma record_predictable (N : HalfLine.Rain a P 𝓕) (μ : State) (d : ℝ) (hf : MeasurableSet F) :
    HalfLine.PredictableDensity 𝓕 ((recordBuild a hf).field N.N μ d) := by
  have hp : SPDE.Predictable (HalfLine.extendTime 𝓕) (countField N.extend F μ d) :=
    Counting.predictable_pull (j := N.extend.config) (u := beforeCounts a d F μ)
      N.extend.config_adapted (beforeCounts_pred a d μ hf)
  simpa using! HalfLine.pred_down hp

end Manuscript

#print axioms Manuscript.recordBuild
#print axioms Manuscript.record_input
#print axioms Manuscript.record_predictable

