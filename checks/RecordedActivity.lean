import checks.MeasurableScans

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
namespace FindMark
variable {D F : Set Mark} {m : Measure Mark} {p q : Mark}
lemma actual_stream (h : Good a d μ ω) (hf : N ω F < ∞) :
    Stream (N ω) (actual a d F μ ω) := by
  refine ⟨h.marks.mono (fun _ hp => hp.2.1),fun t => ?_⟩
  refine (measure_mono (t := F ∪ live a d t μ ω) ?_).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hf,h.finite _⟩))
  rintro p ⟨hp,ht⟩
  exact (show p ∈ F ∨ 0 < bill a d μ ω p from hp).imp_right fun hb => ⟨ht,hb⟩

lemma seed_below (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (ht : s < t) (x : ℝ) :
    seed a d (state a d μ s ω) (t-s) x ≤ limit a d μ ω t x := by
  rw [advance_seed hs (h.raw ha hd s) (sub_pos.mpr ht),add_sub_cancel]
  refine le_trans ?_ (congrFun (congrFun (congrFun (fixed ha d μ) ω) t) x).le
  exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)

lemma propose_subset (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s) (F) :
    propose a d F s (state a d μ s ω) ⊆ actual a d F μ ω ∩ later s := by
  rintro p ⟨hp,hi⟩
  exact ⟨hi.imp_right (fun hu => hu.trans_le (jump_mono ha _ _
    (seed_below h ha hd hs hp _))),(later_iff _ _).mpr hp⟩

lemma actual_meas (a d μ) (hf : MeasurableSet F) :
    MeasurableSet {z : World × Mark | z.2 ∈ actual a d F μ z.1} :=
  (measurable_snd hf).union (measurableSet_lt measurable_const (mbill a d μ measurable_fst measurable_snd))

lemma actual_ae (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hf : MeasurableSet F) (hF : intensity a F < ∞) :
    ∀ᵐ w ∂base a, Good a d μ w ∧ Stream (N w) (actual a d F μ w) := by
  filter_upwards [good ha hd μ,finite_count (intensity a) hf hF] with w hw h
  exact ⟨hw,actual_stream hw h⟩

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.actual_stream
#print axioms Manuscript.Details.FindMark.seed_below
#print axioms Manuscript.Details.FindMark.propose_subset
#print axioms Manuscript.Details.FindMark.actual_meas
#print axioms Manuscript.Details.FindMark.actual_ae

