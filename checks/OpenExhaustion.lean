import checks.ManyCoordinates
import Mathlib.Topology.UrysohnsLemma

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open TopologicalSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {U V K : Set X}

omit [T2Space X] in
lemma open_exhaustion (hU : IsOpen U) :
    ∃ K V : ℕ → Set X, Monotone K ∧ Monotone V ∧ (∀ n, IsCompact (K n)) ∧
      (∀ n, IsOpen (V n)) ∧ (∀ n, V n ⊆ K n) ∧ (∀ n, K n ⊆ U) ∧
      ⋃ n, V n = U ∧ ⋃ n, K n = U := by
  let := hU.locallyCompactSpace
  let R := CompactExhaustion.choice (↥U)
  let C := fun n => Subtype.val '' (R n)
  let O := fun n => Subtype.val '' interior (R n)
  have hC (n) : C n ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have ho (n) : O n ⊆ C n := image_mono interior_subset
  have he : U ⊆ ⋃ n, O n := by
    intro x hx
    obtain ⟨n,hn⟩ := R.exists_mem ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨n+1,⟨x,hx⟩,R.subset_interior_succ n hn,rfl⟩
  exact ⟨C,O,(fun _ _ h => image_mono (R.subset h)),
    (fun _ _ h => image_mono (interior_mono (R.subset h))),
    (fun n => (R.isCompact n).image continuous_subtypeVal),
    (fun _ => hU.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior),ho,hC,
    Subset.antisymm (iUnion_subset fun n => (ho n).trans (hC n)) he,
    Subset.antisymm (iUnion_subset hC) (he.trans (iUnion_mono ho))⟩

omit [SecondCountableTopology X] in
lemma support_test (hc : IsCompact K) (ho : IsOpen U) (h : K ⊆ U) :
    ∃ f : X → ℝ, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      EqOn f 1 K ∧ ∀ x, f x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨L,_,hL,hs,hl⟩ := exists_compact_closed_between hc ho h
  obtain ⟨f,hf,hz,hc',hb⟩ := exists_continuous_one_zero_of_isCompact hc
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hs)
  refine ⟨f,f.continuous,hc',Subset.trans (closure_minimal ?_ hL) hl,hf,hb⟩
  intro x hx
  apply interior_subset
  exact by_contra fun hn => hx (hz (show x ∈ (interior L)ᶜ from hn))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.open_exhaustion
#print axioms Manuscript.Mesh.support_test

