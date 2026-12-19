import checks.JointRecovery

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
variable {σ : ℕ → ProbabilityMeasure (ι → JointRecord)}

def packPair (r : JointRecord) : SampleSpace := (r.1,enclose r.2)

def packFamily (r : ι → JointRecord) : ι → SampleSpace := fun i => packPair (r i)

lemma packPair_meas : Measurable packPair :=
  measurable_fst.prodMk (enclose_meas.comp measurable_snd)

omit [Countable ι] in
lemma packFamily_meas : Measurable (packFamily (ι := ι)) :=
  Measurable.of_eval fun i => packPair_meas.comp (measurable_pi_apply i)

def packLaws (σ : ℕ → ProbabilityMeasure (ι → JointRecord)) (k : ℕ) :=
  (σ k).map packFamily

/-- Each coordinate has its own regularized joint law. Couplings between
coordinates need not be induced by any one filtration before the limit. -/
structure RegularRecords (R : ∀ i, Rain a (Q i) (ℋ i)) (μ : ι → SPDE.State)
    (δ : ι → ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (ι → JointRecord)) : Prop where
  pos : ∀ i k, 0 < δ i k
  limit : ∀ i, Tendsto (δ i) atTop (𝓝[>] 0)
  marginal : ∀ i k, (σ k : Measure (ι → JointRecord)).map (fun r => r i) =
    (Q i).map (record (fun n => sampleField (R i) (μ i) n (δ i k)) (R i).N)

omit [Countable ι] in
lemma packLaws_apply (σ : ℕ → ProbabilityMeasure (ι → JointRecord)) (k : ℕ) :
    (packLaws σ k : Measure (ι → SampleSpace)) = (σ k : Measure (ι → JointRecord)).map packFamily :=
  ProbabilityMeasure.toMeasure_map (σ k)

omit [Countable ι] in
theorem RegularRecords.laws (h : RegularRecords R μ δ σ) : FamilyLaw R μ δ (packLaws σ) := by
  refine ⟨h.pos,h.limit,fun i k => ?_⟩
  rw [packLaws_apply,Measure.map_map (measurable_pi_apply i) packFamily_meas]
  change (σ k : Measure (ι → JointRecord)).map (packPair ∘ fun r => r i) = _
  rw [← Measure.map_map packPair_meas (measurable_pi_apply i),h.marginal,
    Measure.map_map packPair_meas (record_meas (fun _ => sampleField_meas _ _ _ _) (R i).measurable),
    sampling_measure]
  rfl

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.packPair_meas
#print axioms Manuscript.Mesh.packFamily_meas
#print axioms Manuscript.Mesh.packLaws_apply
#print axioms Manuscript.Mesh.RegularRecords.laws

