import checks.FamilySolution
import checks.LimitExtraction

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

variable {ι : Type*} {Δ : ι → Type*} [m : ∀ i, MeasurableSpace (Δ i)]
  {Q : ∀ i, Measure (Δ i)} {ℋ : ∀ i, Filtration ℝ (m i)}
  {a : ℝ} {μ : ι → SPDE.State} {δ : ι → ℕ → ℝ}
  {R : ∀ i, Rain a (Q i) (ℋ i)} [∀ i, IsProbabilityMeasure (Q i)]
variable [Countable ι] {ρs : ℕ → ProbabilityMeasure (ι → SampleSpace)}
  {ρ : ProbabilityMeasure (ι → SampleSpace)} {κ : ℕ → ℕ}

structure FamilyLaw (R : ∀ i, Rain a (Q i) (ℋ i)) (μ : ι → SPDE.State)
    (δ : ι → ℕ → ℝ) (ρs : ℕ → ProbabilityMeasure (ι → SampleSpace)) : Prop where
  pos : ∀ i k, 0 < δ i k
  limit : ∀ i, Tendsto (δ i) atTop (𝓝[>] 0)
  marginal : ∀ i k, (ρs k : Measure (ι → SampleSpace)).map (fun z => z i) =
    (samplingLaw (R i) (μ i) (δ i k) : Measure SampleSpace)

omit [Countable ι] in
lemma FamilyLaw.compact_coordinate (h : FamilyLaw R μ δ ρs) (ha : a ∈ Ioo (1:ℝ) 2)
    (i : ι) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set SampleSpace, IsCompact K ∧ ∀ k,
      (ρs k : Measure (ι → SampleSpace)) {z | z i ∉ K} ≤ ε := by
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  obtain ⟨C,hC,hf⟩ := samples_compact (R i) ha (μ i) (ENNReal.ofReal_pos.mp hr)
  refine ⟨C,hC,fun k => ?_⟩
  change (ρs k : Measure (ι → SampleSpace)) ((fun z => z i) ⁻¹' Cᶜ) ≤ ε
  rw [← Measure.map_apply (measurable_pi_apply i) hC.measurableSet.compl, h.marginal,
    sampling_measure,Measure.map_apply (sampling_meas _ _ _) hC.measurableSet.compl,
    ← ofReal_measureReal (measure_ne_top _ _)]
  exact (ENNReal.ofReal_le_ofReal (hf _ (h.pos i k))).trans hr'.le

theorem FamilyLaw.compact (h : FamilyLaw R μ δ ρs) (ha : a ∈ Ioo (1:ℝ) 2) :
    IsCompact (closure (range ρs)) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨b,hb,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose K hK he using fun i => h.compact_coordinate ha i (hb i)
  refine ⟨_,isCompact_univ_pi hK,fun L ⟨q,⟨k,hk⟩,hq⟩ => ?_⟩
  rw [← hq,← hk]
  have hu : (univ.pi K)ᶜ ⊆ ⋃ i, {z | z i ∉ K i} := by
    intro z hz
    by_contra hc
    exact hz (fun i _ => Classical.byContradiction fun hn => hc (mem_iUnion.mpr ⟨i,hn⟩))
  exact (measure_mono hu).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum fun i => he i k).trans hs.le))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.FamilyLaw.compact_coordinate
#print axioms Manuscript.Mesh.FamilyLaw.compact

