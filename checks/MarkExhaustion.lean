import checks.SampledSolution
import checks.NoiseLayers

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

def markExhaust : CompactExhaustion (↥positiveSize) := by
  let := positiveSize_open.locallyCompactSpace
  exact CompactExhaustion.choice _

def markBox (n : ℕ) := Subtype.val '' (markExhaust n)

lemma markBox_compact (n) : IsCompact (markBox n) :=
  (markExhaust.isCompact n).image continuous_subtypeVal

lemma markBox_inside (n) : markBox n ⊆ positiveSize :=
  image_subset_iff.mpr fun x _ => x.property

lemma markBox_grow (n) : markBox n ⊆ interior (markBox (n+1)) := by
  have hi := positiveSize_open.isOpenMap_subtypeVal _ (isOpen_interior
    (s := markExhaust (n+1)))
  exact (image_mono (markExhaust.subset_interior_succ n)).trans
    (interior_maximal (image_mono interior_subset) hi)

lemma markBox_cover : (⋃ n, markBox n) = positiveSize := by
  apply Subset.antisymm (iUnion_subset markBox_inside)
  intro p hp
  obtain ⟨n,hn⟩ := markExhaust.exists_mem ⟨p,hp⟩
  exact mem_iUnion.mpr ⟨n,⟨p,hp⟩,hn,rfl⟩

lemma markBox_contains (hc : IsCompact K) (hk : K ⊆ positiveSize) :
    ∃ i, K ⊆ interior (markBox i) := by
  have hm : Monotone markBox := monotone_nat_of_le_succ fun i =>
    (markBox_grow i).trans interior_subset
  refine hc.elim_directed_cover (fun i => interior (markBox i)) (fun _ => isOpen_interior)
    ?_ (Monotone.directed_le fun _ _ h => interior_mono (hm h))
  intro p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp (markBox_cover.symm ▸ hk hp : p ∈ ⋃ n, markBox n)
  exact mem_iUnion.mpr ⟨n+1,markBox_grow n hn⟩

def markSlice := disjointed markBox

lemma markSlice_meas (n) : MeasurableSet (markSlice n) :=
  MeasurableSet.disjointed (fun i => (markBox_compact i).measurableSet) n

lemma markShell_inside (n) : closure (markSlice n) ⊆ markBox n :=
  closure_minimal (disjointed_subset _ _) (markBox_compact n).isClosed

lemma markShell_outside (hij : i < j) :
    closure (markSlice j) ⊆ (interior (markBox i))ᶜ := by
  refine closure_minimal ?_ isOpen_interior.isClosed_compl
  rw [markSlice,disjointed_eq_inter_compl]
  exact fun p hp h => mem_iInter₂.mp hp.2 i hij (interior_subset h)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.markBox_contains
#print axioms Manuscript.Mesh.markShell_inside
#print axioms Manuscript.Mesh.markShell_outside

