import checks.CountableFactor

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

variable {E D : Type*} [TopologicalSpace E]
  [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
  [Nonempty D] [StandardBorelSpace D]
  {Y : E → Measure StableHeat.Mark} {g : Measure StableHeat.Mark → D}

def positiveSize := {p : StableHeat.Mark | 0 < p.2.2}

lemma positiveSize_open : IsOpen positiveSize :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_snd)

structure Vague (Y : E → Measure StableHeat.Mark) : Prop where
  region : ∀ z, ∀ᵐ p ∂Y z, p ∈ positiveSize
  finite : ∀ z, FiniteInside positiveSize (Y z)
  tests : ∀ f : TestFamily positiveSize, Continuous fun z => observe f (Y z)

def listTests (s : Set (TestFamily positiveSize)) (μ : Measure StableHeat.Mark) (i : ↥s) :=
  observe i.val μ

lemma listTests_meas (s : Set (TestFamily positiveSize)) : Measurable (listTests s) :=
  Measurable.of_eval fun i => Counting.mread i.val.property.1.measurable

lemma Vague.coordinate (h : Vague Y) (s : Set (TestFamily positiveSize)) :
    Continuous (listTests s ∘ Y) := continuous_pi fun i => h.tests i.val

lemma Vague.measurable [MeasurableSpace E] [OpensMeasurableSpace E] (h : Vague Y) :
    Measurable Y :=
  vague_measurable positiveSize_open h.region h.finite (fun i => (h.tests i).measurable)

theorem Vague.factor (h : Vague Y) (hg : Measurable g) :
    ∃ s : Set (TestFamily positiveSize), s.Countable ∧
      ∃ k : (↥s → ℝ) → D, Measurable k ∧ g ∘ Y = k ∘ (listTests s ∘ Y) := by
  let v := fun (i : TestFamily positiveSize) z => observe i (Y z)
  let := sightings v
  have hm : Measurable Y :=
    vague_measurable positiveSize_open h.region h.finite (sighting v)
  exact countable_factor (r := v) (hg.comp hm)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.positiveSize_open
#print axioms Manuscript.Mesh.listTests_meas
#print axioms Manuscript.Mesh.Vague.coordinate
#print axioms Manuscript.Mesh.Vague.measurable
#print axioms Manuscript.Mesh.Vague.factor

