import checks.TightAllTimes

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {p : StableHeat.Mark} {i j n : ℕ} {K : Set StableHeat.Mark} {ν : Measure StableHeat.Mark}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d : ℝ} {R : Rain a P ℱ} {δ : ℕ → ℝ} {μ : SPDE.State}
  [IsProbabilityMeasure P]

scoped instance sampleOpen : OpensMeasurableSpace SampleSpace := inferInstance

lemma sampling_measure (R : Rain a P ℱ) (μ d) :
    (samplingLaw R μ d : Measure SampleSpace) = P.map (sampling R μ d) :=
  ProbabilityMeasure.toMeasure_map (⟨P,inferInstance⟩ : ProbabilityMeasure Ω)

lemma sampling_compact (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State)
    (hd : ∀ n, 0 < δ n) :
    IsCompact (closure (range (samplingLaw R μ ∘ δ))) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨r,_,hr,he⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨C,hC,h⟩ := samples_compact R ha μ (ENNReal.ofReal_pos.mp hr)
  refine ⟨C,hC,fun L ⟨q,⟨i,hi⟩,hq⟩ => ?_⟩
  rw [← hq,← hi,comp_apply,sampling_measure,Measure.map_apply
    (sampling_meas _ _ _) hC.measurableSet.compl,← ofReal_measureReal (measure_ne_top _ _)]
  exact (ENNReal.ofReal_le_ofReal (h _ (hd i))).trans he.le

theorem sampling_subsequence (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State)
    (hd : ∀ n, 0 < δ n) :
    ∃ (κ : ℕ → ℕ) (ρ : ProbabilityMeasure SampleSpace), StrictMono κ ∧
      Tendsto (samplingLaw R μ ∘ (δ ∘ κ)) atTop (𝓝 ρ) := by
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure SampleSpace) :=
    instMetrizableSpaceProbabilityMeasure _
  obtain ⟨ρ,_,κ,hk,h⟩ := (sampling_compact R ha μ hd).tendsto_subseq
    (x := samplingLaw R μ ∘ δ) (fun i => subset_closure (mem_range_self i))
  exact ⟨κ,ρ,hk,h⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.sampling_measure
#print axioms Manuscript.Mesh.sampling_compact
#print axioms Manuscript.Mesh.sampling_subsequence

