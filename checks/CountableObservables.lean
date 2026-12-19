import checks.VagueMeasurable

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

variable {E ι D : Type*} {r : ι → E → ℝ} {s t : Set ι}

def watch (r : ι → E → ℝ) (s : Set ι) (x : E) (i : ↥s) := r i.val x

@[instance_reducible] def sight (r : ι → E → ℝ) (s : Set ι) :=
  MeasurableSpace.comap (watch r s) inferInstance

lemma watch_meas (r : ι → E → ℝ) (s) :
    Measurable[sight r s] (watch r s) := Measurable.of_comap_le le_rfl

lemma sight_mono (r : ι → E → ℝ) (h : s ⊆ t) : sight r s ≤ sight r t := by
  let := sight r t
  have hm : Measurable[sight r t] (watch r s) :=
    Measurable.of_eval fun i => (measurable_pi_apply (inclusion h i)).comp (watch_meas r t)
  exact hm.comap_le

@[instance_reducible] def sightings (r : ι → E → ℝ) : MeasurableSpace E where
  MeasurableSet' A := ∃ s : Set ι, s.Countable ∧ MeasurableSet[sight r s] A
  measurableSet_empty := ⟨∅,countable_empty,by let := sight r ∅; exact MeasurableSet.empty⟩
  measurableSet_compl := by
    rintro A ⟨s,hs,hm⟩
    exact ⟨s,hs,hm.compl⟩
  measurableSet_iUnion := by
    intro A h
    choose s hs hm using h
    exact ⟨⋃ n, s n,countable_iUnion hs,
      MeasurableSet.iUnion fun n => sight_mono r (subset_iUnion s n) _ (hm n)⟩

lemma sighting (r : ι → E → ℝ) (i) : Measurable[sightings r] (r i) := by
  intro A hA
  have hm : Measurable[sight r {i}] (r i) :=
    (measurable_pi_apply (⟨i,mem_singleton _⟩ : ↥({i} : Set ι))).comp (watch_meas r {i})
  exact ⟨{i},countable_singleton _,hm hA⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.watch_meas
#print axioms Manuscript.Mesh.sight_mono
#print axioms Manuscript.Mesh.sighting

