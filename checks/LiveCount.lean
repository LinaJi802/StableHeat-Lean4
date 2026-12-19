import checks.InitialJumpRate
import StableHeat.Picard.Points

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Levy Cut Cloud
variable {a d v u x y z r t b s T R C : ℝ} {μ η : SPDE.State} {n k : ℕ}
  {ω : World} {p : Mark}

def liveCount (a d : ℝ) (μ : SPDE.State) (t : ℝ) (ω : World) :=
  Cloud.N ω (Cut.live a d t μ ω)

lemma liveCount_mono (a d μ ω) : Monotone (fun t => liveCount a d μ t ω) :=
  fun _ _ h => measure_mono (live_mono a d μ ω h)

lemma liveCount_meas (a d μ t) : Measurable (liveCount a d μ t) := by
  let F := fun ω : World => (Cut.live a d t μ ω).indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable (uncurry F) := measurable_const.indicator (mlive a d t μ)
  have he : liveCount a d μ t = (fun ω => ∫⁻ p, F ω p ∂Cloud.N ω) := by
    funext ω
    have hs : MeasurableSet (Cut.live a d t μ ω) :=
      (measurable_const.prodMk measurable_id') (mlive a d t μ)
    exact (lintegral_indicator_one hs).symm
  rw [he]
  exact Cloud.mN measurable_id' hm

lemma liveCount_before (a d μ ω p) (ht : t < p.1) :
    liveCount a d μ t (mark a ω p) = liveCount a d μ t ω := by
  have he : Cut.live a d t μ (mark a ω p) = Cut.live a d t μ ω := by
    ext q
    by_cases hq : q.1 ∈ Ioc 0 t
    · have hf := limit_before a d μ ω q.1 q.2.1 p (hq.2.trans ht.le)
      simp only [Cut.live,mem_ofPred_eq,bill,pay,hf]
    · simp only [Cut.live,mem_ofPred_eq,hq,false_and]
  have hs : MeasurableSet (Cut.live a d t μ ω) :=
    (measurable_const.prodMk measurable_id') (mlive a d t μ)
  have hp : p ∉ Cut.live a d t μ ω := fun h => ht.not_ge h.1.2
  rw [liveCount,he,mark,Cloud.add_N,add_apply,Measure.dirac_apply' _ hs,
    indicator_of_notMem hp,add_zero]
  rfl

lemma liveCount_adapted (a d μ t) : Measurable[flow a t] (liveCount a d μ t) :=
  Cloud.past_map (liveCount_meas a d μ t) (liveCount_before a d μ)

lemma liveCount_card (h : Good a d μ ω) (t) :
    liveCount a d μ t ω = (h.points t).card := by
  have hm : MeasurableSet (Cut.live a d t μ ω) :=
    (measurable_const.prodMk measurable_id') (mlive a d t μ)
  rw [liveCount,← lintegral_indicator_one hm,h.lsum (T := t)
    (fun p hp => by_contra fun hh => hp (indicator_of_notMem hh _))]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞))
    (fun _ hp => indicator_of_mem (h.mem.mp hp).1 _)]
  simp

end Details

end Manuscript

#print axioms Manuscript.Details.liveCount_mono
#print axioms Manuscript.Details.liveCount_meas
#print axioms Manuscript.Details.liveCount_before
#print axioms Manuscript.Details.liveCount_adapted
#print axioms Manuscript.Details.liveCount_card

