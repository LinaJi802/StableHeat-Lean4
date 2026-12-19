import checks.LiveCount
import Mathlib.Probability.Process.HittingTime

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

def liveStop (a d : ℝ) (μ : SPDE.State) (n : ℕ) (ω : World) :=
  Function.hittingAfter (fun t => liveCount a d μ t ω) (Ici (n:ℝ≥0∞)) (0:ℝ)

lemma liveStop_infinite (a d μ n ω) :
    liveStop a d μ n ω = ⊤ ↔ ∀ t ≥ (0:ℝ), liveCount a d μ t ω < n := by
  simp only [liveStop,Function.hittingAfter_eq_top_iff,mem_Ici,not_le]

lemma liveStop_lt (a d μ n ω t) :
    liveStop a d μ n ω < (t : ℝ) ↔
      ∃ s ∈ Ico (0:ℝ) t, (n:ℝ≥0∞) ≤ liveCount a d μ s ω :=
  Function.hittingAfter_lt_iff

lemma liveStop_rat (a d μ n t) :
    {ω | liveStop a d μ n ω < (t:ℝ)} =
      ⋃ q : ℚ, ⋃ _ : (q:ℝ) ∈ Ico (0:ℝ) t, {ω | (n:ℝ≥0∞) ≤ liveCount a d μ q ω} := by
  ext ω
  simp only [mem_ofPred_eq,liveStop_lt,mem_iUnion,exists_prop]
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨q,hq,hr⟩ := exists_rat_btwn hs.2
    exact ⟨q,⟨hs.1.trans hq.le,hr⟩,h.trans (liveCount_mono _ _ _ _ hq.le)⟩
  · rintro ⟨q,hq,h⟩
    exact ⟨q,hq,h⟩

theorem liveStop_stopping (a d μ n) : IsStoppingTime (flow a) (liveStop a d μ n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  rw [liveStop_rat]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro hq
  exact (flow a).mono hq.2.le _ ((liveCount_adapted a d μ q) measurableSet_Ici)

lemma liveStop_earlier (a d μ n ω p) (ht : t ≤ p.1) :
    (t ≤ liveStop a d μ n (mark a ω p)) ↔ t ≤ liveStop a d μ n ω := by
  rw [← not_lt,← not_lt (b := (t:WithTop ℝ)),liveStop_lt,liveStop_lt]
  apply not_congr
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [liveCount_before a d μ ω p (hs.2.trans_le ht)]

end Details

end Manuscript

#print axioms Manuscript.Details.liveStop_infinite
#print axioms Manuscript.Details.liveStop_lt
#print axioms Manuscript.Details.liveStop_rat
#print axioms Manuscript.Details.liveStop_stopping
#print axioms Manuscript.Details.liveStop_earlier

