import checks.SignedHeat

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open TopologicalSpace
variable {E : Type*} [TopologicalSpace E] [SecondCountableTopology E] {F : ℝ → E}

omit [SecondCountableTopology E] in
lemma right_open_exceptions (hf : IsRightContinuous F) {U : Set E} (hu : IsOpen U) :
    (F ⁻¹' U \ interior (F ⁻¹' U)).Countable := by
  let s := F ⁻¹' U \ interior (F ⁻¹' U)
  refine (countable_setOfPred_isolated_right_within (s := s)).mono ?_
  intro x hx
  refine ⟨hx,?_⟩
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show F ⁻¹' U ∈ 𝓝[>] x from (hf x) (hu.mem_nhds hx.1))
  rw [← empty_mem_iff_bot,mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Iio b,Iio_mem_nhds hb,?_⟩
  intro y hy
  exact (hy.2.1.2 (interior_maximal he isOpen_Ioo ⟨hy.2.2,hy.1⟩)).elim

theorem countable_right_jumps (hf : IsRightContinuous F) :
    {x | ¬ContinuousAt F x}.Countable := by
  have h := (countable_countableBasis E).biUnion (fun U hu =>
    right_open_exceptions hf (isOpen_of_mem_countableBasis hu))
  refine h.mono ?_
  intro x hx
  by_contra h'
  refine hx (tendsto_def.mpr ?_)
  intro A ha
  obtain ⟨U,hu,hx,hs⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp ha
  refine mem_of_superset (show F ⁻¹' U ∈ 𝓝 x from mem_interior_iff_mem_nhds.mp ?_)
    (Set.preimage_mono hs)
  exact not_not.mp fun hh => h' (mem_biUnion hu ⟨hx,hh⟩)

end Details

end Manuscript

#print axioms Manuscript.Details.right_open_exceptions
#print axioms Manuscript.Details.countable_right_jumps

