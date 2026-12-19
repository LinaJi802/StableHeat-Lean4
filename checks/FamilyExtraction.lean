import checks.FamilyTightness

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

def familyField (i : ι) (n : ℕ) (z : ι → SampleSpace) := limitProjection n (z i)
def familyMarks (i : ι) (z : ι → SampleSpace) := limitMarks (z i)

omit [Countable ι] in
lemma family_cont (i : ι) (n : ℕ) : Continuous (familyField i n) :=
  (projection_cont n).comp (continuous_apply i)

omit [Countable ι] in
lemma family_vague (i : ι) : Vague (familyMarks i) :=
  marks_vague.comp (continuous_apply i)

theorem FamilyLaw.extract (h : FamilyLaw R μ δ ρs) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ (κ : ℕ → ℕ) (ρ : ProbabilityMeasure (ι → SampleSpace)), StrictMono κ ∧
      Tendsto (ρs ∘ κ) atTop (𝓝 ρ) := by
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure (ι → SampleSpace)) :=
    instMetrizableSpaceProbabilityMeasure _
  obtain ⟨ρ,_,κ,hk,hc⟩ := (h.compact ha).tendsto_subseq
    (x := ρs) (fun i => subset_closure (mem_range_self i))
  exact ⟨κ,ρ,hk,hc⟩

lemma FamilyLaw.coordinate (h : FamilyLaw R μ δ ρs) (ha : a ∈ Ioo (1:ℝ) 2)
    (hk : StrictMono κ) (hc : Tendsto (ρs ∘ κ) atTop (𝓝 ρ)) (i : ι) :
    LimitSamples (R i) (μ i) (δ i ∘ κ) (ρs ∘ κ) ρ (familyField i) (familyMarks i) := by
  refine ⟨fun _ => h.pos i _,(h.limit i).comp hk.tendsto_atTop,
    family_cont i,family_vague i,hc,fun k => ?_⟩
  change (ρs (κ k) : Measure (ι → SampleSpace)).map
    (record limitProjection limitMarks ∘ fun z => z i) = _
  rw [← Measure.map_map (record_meas (fun n => (projection_cont n).measurable)
    marks_vague.measurable) (measurable_pi_apply i),h.marginal]
  exact sampling_before _ ha _ _

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.family_cont
#print axioms Manuscript.Mesh.family_vague
#print axioms Manuscript.Mesh.FamilyLaw.extract
#print axioms Manuscript.Mesh.FamilyLaw.coordinate

