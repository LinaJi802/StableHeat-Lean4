import checks.JoinedPairings

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

lemma classical_test (hf : MemLp f 2 m) (hu : MemLp u 2 m) (hd : ∀ x, HasDerivAt f (u x) x) :
    p.Admissible f u := by
  have h (x) : HasDerivAt (avg f) (side u x) x := by
    refine (((hd x).add ((hd (-x)).comp x (hasDerivAt_id' x).neg)).div_const 2).congr_deriv ?_
    unfold side
    ring
  exact ⟨hf,hu,fun z _ => (h z).continuousAt.continuousWithinAt,
    (h _).continuousAt.continuousWithinAt,fun z _ _ => h z⟩

lemma avg_inner (hx : x ∈ Icc 0 p.b) : avg p.test x = p.g x := by
  obtain ⟨e,d,_⟩ := p.inside hx
  rw [avg,e,d]
  ring

lemma avg_outer (hx : p.b ≤ x) : avg p.test x = p.c*poly x := by
  rcases hx.eq_or_lt with rfl|h
  · exact (p.avg_inner ⟨p.hb.le,le_rfl⟩).trans p.splice
  obtain ⟨e,d,_⟩ := p.outside h
  rw [avg,e,d]
  ring

lemma self_test : p.Admissible p.test p.slope := by
  have hc : ContinuousOn (avg p.test) (Ici p.b) :=
    (show Continuous (fun t => p.c*poly t) by unfold poly; fun_prop).continuousOn.congr
      (fun _ ht => p.avg_outer ht)
  refine ⟨p.test_mem,p.slope_mem,p.eqn.continuous.congr (fun _ h => p.avg_inner h),
    hc _ self_mem_Ici,?_⟩
  intro x hx hn
  rcases hn.lt_or_gt with h|h
  · obtain ⟨_,_,e,d,_⟩ := p.inside ⟨hx.le,h.le⟩
    rw [side,e,d,show (p.v x - -p.v x)/2 = p.v x by ring]
    exact (p.dg ⟨hx,h⟩).congr_of_eventuallyEq ((eventually_mem_set.mpr
      (Icc_mem_nhds hx h)).mono fun _ ht => p.avg_inner ht)
  obtain ⟨_,_,e,d,_⟩ := p.outside h
  rw [side,e,d,show (p.c*dpoly x - -(p.c*dpoly x))/2 = p.c*dpoly x by ring]
  exact (p.outer_equation x).1.congr_of_eventuallyEq ((eventually_mem_set.mpr
    (Ici_mem_nhds h)).mono fun _ ht => p.avg_outer ht)

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.classical_test
#print axioms Manuscript.Enclosure.Patch.avg_inner
#print axioms Manuscript.Enclosure.Patch.avg_outer
#print axioms Manuscript.Enclosure.Patch.self_test
