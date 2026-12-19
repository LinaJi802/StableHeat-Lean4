import checks.VagueTimeBounds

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

variable {E : Type*} [TopologicalSpace E] {Y : E → Measure StableHeat.Mark}
  {ν : Measure StableHeat.Mark} {s : ℝ} {f : TestFamily positiveSize} {x : E}

theorem Vague.later_positive (h : Vague Y) (hp : ∀ᵐ p ∂Y x, p.1 ≠ s)
    (hf : ∀ p, 0 ≤ f.val p) : ContinuousAt (fun z => observe f (later s (Y z))) x := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨n, hn⟩ := ((timeWeight_limit (h.finite x) hp f 0).eventually (lt_mem_nhds hb)).exists
    filter_upwards [((h.tests (timeWeight f s 0 n)).tendsto x).eventually (lt_mem_nhds hn)] with z hz
    exact lt_of_lt_of_le hz (timeWeight_bounds (h.finite z) hf _ _).1
  · intro b hb
    obtain ⟨n, hn⟩ := ((timeWeight_limit (h.finite x) hp f 1).eventually (gt_mem_nhds hb)).exists
    filter_upwards [((h.tests (timeWeight f s 1 n)).tendsto x).eventually (gt_mem_nhds hn)] with z hz
    exact lt_of_le_of_lt (timeWeight_bounds (h.finite z) hf _ _).2 hz

def composeTest (f : TestFamily positiveSize) (g : ℝ → ℝ) (hc : Continuous g) (hg : g 0 = 0) :
    TestFamily positiveSize := by
  have he : tsupport (g ∘ f.val) ⊆ tsupport f.val :=
    closure_mono (fun p (hp : g (f.val p) ≠ 0) (he : f.val p = 0) =>
      hp ((congrArg g he).trans hg))
  exact ⟨g ∘ f.val,hc.comp f.property.1,
    f.property.2.1.of_isClosed_subset (isClosed_tsupport _) he,he.trans f.property.2.2⟩

theorem Vague.later_at (h : Vague Y) (hp : ∀ᵐ p ∂Y x, p.1 ≠ s)
    (f : TestFamily positiveSize) : ContinuousAt (fun z => observe f (later s (Y z))) x := by
  let u := composeTest f (fun x => max x 0) (by fun_prop) (by simp)
  let v := composeTest f (fun x => max (-x) 0) (by fun_prop) (by simp)
  have eq z : observe f (later s (Y z)) =
      observe u (later s (Y z)) - observe v (later s (Y z)) := by
    unfold observe later
    rw [← integral_sub ((h.finite z).test_integrable u).restrict
                       ((h.finite z).test_integrable v).restrict]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    change f.val p = max (f.val p) 0 - max (-f.val p) 0
    rcases le_total (f.val p) 0 with he|he
    · rw [max_eq_right he,max_eq_left (neg_nonneg.mpr he),zero_sub,neg_neg]
    rw [max_eq_left he,max_eq_right (neg_nonpos.mpr he),sub_zero]
  simp_rw [eq]
  exact (h.later_positive (f := u) hp (fun _ => le_max_right ..)).sub
    (h.later_positive (f := v) hp (fun _ => le_max_right ..))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Vague.later_positive
#print axioms Manuscript.Mesh.Vague.later_at

