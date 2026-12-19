import checks.CountableObservables

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

variable {E ι D : Type*} {r : ι → E → ℝ} {s t : Set ι}
open TopologicalSpace
variable [TopologicalSpace D] [mD : MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
  [Nonempty D] [StandardBorelSpace D]

omit [Nonempty D] [StandardBorelSpace D] in
lemma countable_sight {g : E → D} (hg : Measurable[sightings r] g) :
    ∃ t : Set ι, t.Countable ∧ Measurable[sight r t] g := by
  obtain ⟨b,hb,_,hu⟩ := exists_countable_basis D
  let := hb.to_subtype
  have he (i : ↥b) : ∃ s : Set ι, s.Countable ∧ MeasurableSet[sight r s] (g ⁻¹' i.val) :=
    hg (hu.isOpen i.property).measurableSet
  choose s hs hm using he
  let t := ⋃ i, s i
  refine ⟨t,countable_iUnion hs,?_⟩
  let := sight r t
  rw [show mD = MeasurableSpace.generateFrom b from
    (‹BorelSpace D›.measurable_eq).trans hu.borel_eq_generateFrom]
  apply measurable_generateFrom
  intro A hA
  exact sight_mono r (subset_iUnion s ⟨A,hA⟩) _ (hm ⟨A,hA⟩)

theorem countable_factor {g : E → D} (hg : Measurable[sightings r] g) :
    ∃ t : Set ι, t.Countable ∧ ∃ k : (↥t → ℝ) → D, Measurable k ∧ g = k ∘ watch r t := by
  obtain ⟨t,ht,hg'⟩ := countable_sight hg
  exact ⟨t,ht,Measurable.exists_eq_measurable_comp (f := watch r t) hg'⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.countable_sight
#print axioms Manuscript.Mesh.countable_factor

