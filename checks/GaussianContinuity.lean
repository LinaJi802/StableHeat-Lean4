import checks.GaussianDilation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

namespace Subheat
variable (U : Subheat 1 u)
include U

theorem interval_limit (hw : Width d D u) (hs : 1 ≤ s) :
    Gap.Approach (𝓝[Ici 1] s) (state u) (state u s) := by
  refine ⟨Eventually.mono self_mem_nhdsWithin
    (fun _ ht => (U.state_mem hw ht).aestronglyMeasurable),
    ⟨_,(envelope_mem hw.range.1).const_mul (√(s+1)/Form.Z*D),?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (by linarith : s < s+1))] with t ht h
    exact U.major hw ht h
  exact fun x => (U.state_cont x s hs).tendsto

theorem energy_cont (hw : Width d D u) : ContinuousOn (energy u) (Ici 1) :=
  fun _ hs => (U.interval_limit hw hs).norm

theorem potential_cont (ha : a ∈ Ioo (1:ℝ) 2) (hw : Width d D u) :
    ContinuousOn (potentialPart a u) (Ici 1) :=
  fun _ hs => (U.interval_limit hw hs).potential (Sobolev.potential_bound ha)

lemma slope_limit (ha : a ∈ Ioo (1:ℝ) 2) (hw : Width d D u) (hs : 1 ≤ s) :
    Tendsto (slopeBound a u s) (𝓝[>] s) (𝓝 (-(2*Lambda a/s)*energy u s)) := by
  have hq := U.interval_limit hw hs
  have he := hq.norm
  have hp := hq.potential (Sobolev.potential_bound ha)
  have hx : Tendsto (slopeBound a u s) (𝓝[Ici 1] s) (𝓝 (slopeBound a u s s)) :=
    (((hp.add ((he.const_sub _).const_mul _)).sub (he.const_mul _)).sub_const _).const_mul _
  have eq : slopeBound a u s s = -(2*Lambda a/s)*energy u s := by
    unfold slopeBound
    ring
  rw [← eq]
  exact hx.mono_left (nhdsWithin_mono s (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)))

end Subheat

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Subheat.interval_limit
#print axioms Manuscript.LinearEstimate.Subheat.energy_cont
#print axioms Manuscript.LinearEstimate.Subheat.potential_cont
#print axioms Manuscript.LinearEstimate.Subheat.slope_limit

