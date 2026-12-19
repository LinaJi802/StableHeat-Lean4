import checks.FamilyRecords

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

lemma shared_readback {Ω Ω' : Type*} [p : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℝ m'} (S : Rain a P' ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    {W : Ω → Measure StableHeat.Mark} (hw : Measurable W)
    (he : P.map W = P'.map S.N) : ∀ᵐ w ∂P, unpack (enclose (W w)) = W w := by
  have hf : ∀ᵐ w ∂P, ∀ i, W w (markBox i) < ∞ := by
    refine ae_all_iff.mpr fun i => ?_
    have hm : MeasurableSet {ν : Measure StableHeat.Mark | ν (markBox i) < ∞} :=
      measurableSet_lt (Measure.measurable_coe (markBox_compact i).measurableSet) measurable_const
    rw [← ae_map_iff hw.aemeasurable hm,he,ae_map_iff S.measurable.aemeasurable hm]
    exact (noise_finite S.toNoise ha).mono fun _ h => h _ (markBox_compact i) (markBox_inside i)
  filter_upwards [hf,marks_support hw (he.trans S.shared_law)] with w h h'
  refine enclose_unpack (h'.mono fun _ hp => hp.2) (fun K hK hk => ?_)
  obtain ⟨n,hn⟩ := markBox_contains hK hk
  exact (measure_mono (hn.trans interior_subset)).trans_lt (h n)

def unpackFamily (z : ι → SampleSpace) (i : ι) : JointRecord :=
  record (familyField i) (familyMarks i) z

lemma unpackFamily_meas : Measurable (unpackFamily (ι := ι)) :=
  Measurable.of_eval fun i => record_meas (fun n => (family_cont i n).measurable)
    (family_vague i).measurable

theorem RegularRecords.readback (h : RegularRecords R μ δ σ) (ha : a ∈ Ioo (1:ℝ) 2) (k) :
    (packLaws σ k : Measure (ι → SampleSpace)).map unpackFamily =
      (σ k : Measure (ι → JointRecord)) := by
  rw [packLaws_apply,Measure.map_map unpackFamily_meas packFamily_meas]
  refine (Measure.map_congr ?_).trans Measure.map_id
  have he (i) : (σ k : Measure (ι → JointRecord)).map (Prod.snd ∘ fun r => r i) =
      (Q i).map (R i).N := by
    rw [← Measure.map_map measurable_snd (measurable_pi_apply i),h.marginal,
      Measure.map_map measurable_snd (record_meas (fun _ => sampleField_meas _ _ _ _) (R i).measurable)]
    rfl
  filter_upwards [ae_all_iff.mpr (fun i =>
    shared_readback (R i) ha (measurable_snd.comp (measurable_pi_apply i)) (he i))] with r hr
  exact funext fun i => Prod.ext rfl (hr i)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.shared_readback
#print axioms Manuscript.Mesh.unpackFamily_meas
#print axioms Manuscript.Mesh.RegularRecords.readback

