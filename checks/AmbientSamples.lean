import checks.PacketEncoding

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

abbrev SampleSpace := SequenceFields × Packets

scoped instance fieldsCountable : SecondCountableTopology SequenceFields := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  infer_instance

scoped instance fieldsBorel : BorelSpace SequenceFields := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  infer_instance

scoped instance samplePolish : PolishSpace SampleSpace := by
  have : TopologicalSpace.SeparableSpace SequenceFields := inferInstance
  have : TopologicalSpace.IsCompletelyMetrizableSpace SequenceFields := inferInstance
  have : PolishSpace SequenceFields :=
    instPolishSpaceOfSeparableSpaceOfIsCompletelyMetrizableSpace
  infer_instance

scoped instance sampleBorel : BorelSpace SampleSpace := Prod.borelSpace

def limitProjection (n : ℕ) (z : SampleSpace) := z.1 n

def limitMarks (z : SampleSpace) := unpack z.2

lemma marks_vague : Vague limitMarks := unpack_vague.comp continuous_snd

lemma projection_cont (i) : Continuous (limitProjection i) :=
  (continuous_apply i).comp continuous_fst

def sampling (R : Rain a P ℱ) (μ : SPDE.State) (d : ℝ) (w : Ω) : SampleSpace :=
  (fun i => sampleField R μ i d w,enclose (R.N w))

lemma sampling_meas (R : Rain a P ℱ) (μ : SPDE.State) (d : ℝ) : Measurable (sampling R μ d) :=
  (Measurable.of_eval (f := fun w i => sampleField R μ (i:ℕ) d w)
    (fun _ => sampleField_meas _ _ _ _)).prodMk (enclose_meas.comp R.measurable)

def samplingLaw (R : Rain a P ℱ) (μ : SPDE.State) (d : ℝ) : ProbabilityMeasure SampleSpace :=
  ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure Ω) (sampling R μ d)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.marks_vague
#print axioms Manuscript.Mesh.projection_cont
#print axioms Manuscript.Mesh.sampling_meas

