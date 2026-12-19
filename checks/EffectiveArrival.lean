import checks.BeforeLiveStop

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

lemma next_free (h : Cut.Good a d μ ω) (T : ℝ) :
    ∃ r > T, h.points r ⊆ h.points T := by
  let S := (h.points (T+1)).filter fun p => T < p.1
  obtain ⟨v,hv,hb⟩ : ∃ v > T, ∀ p ∈ S, v ≤ p.1 := by
    by_cases hS : S.Nonempty
    · obtain ⟨p,hp,he⟩ := Finset.exists_min_image S (fun p => p.1) hS
      exact ⟨p.1,(Finset.mem_filter.mp hp).2,he⟩
    · exact ⟨T+1,by linarith,fun p hp => (hS ⟨p,hp⟩).elim⟩
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hv (lt_add_one T))
  refine ⟨r,hr,fun p hp => ?_⟩
  have hu := (h.mem.mp hp)
  have he : p ∈ h.points (T+1) := h.mem.mpr
    ⟨live_mono a d μ ω (lt_min_iff.mp hr').2.le hu.1,hu.2⟩
  have ht : p.1 ≤ T := by
    by_contra! hq
    exact (lt_min_iff.mp hr').1.not_ge
      ((hb p (Finset.mem_filter.mpr ⟨he,hq⟩)).trans hu.1.1.2)
  exact h.mem.mpr ⟨⟨⟨hu.1.1.1,ht⟩,hu.1.2⟩,hu.2⟩

lemma hit_count (h : Cut.Good a d μ ω) (hh : liveStop a d μ n ω ≤ T) :
    (n:ℝ≥0∞) ≤ liveCount a d μ T ω := by
  obtain ⟨r,hr,hp⟩ := next_free h T
  obtain ⟨s,hs,hu⟩ := (liveStop_lt _ _ _ _ _ r).mp (hh.trans_lt (WithTop.coe_lt_coe.mpr hr))
  refine (hu.trans (liveCount_mono a d μ ω hs.2.le)).trans ?_
  dsimp only
  rw [liveCount_card h,liveCount_card h]
  exact_mod_cast Finset.card_le_card hp

theorem hit_count_iff (h : Cut.Good a d μ ω) (ht : 0 ≤ T) :
    liveStop a d μ n ω ≤ T ↔ (n:ℝ≥0∞) ≤ liveCount a d μ T ω :=
  ⟨hit_count h,fun hu => Function.hittingAfter_le_of_mem ht hu⟩

lemma arrival_time (h : Cut.Good a d μ ω) (hh : liveStop a d μ n ω ≤ T) :
    ∃ t ≤ T, liveStop a d μ n ω = t ∧ n ≤ (h.points t).card := by
  let t := (liveStop a d μ n ω).untop (ne_top_of_le_ne_top WithTop.coe_ne_top hh)
  have he : liveStop a d μ n ω = t := (WithTop.coe_untop _ _).symm
  have hp := hit_count h he.le
  rw [liveCount_card h] at hp
  exact ⟨t,WithTop.coe_le_coe.mp (he.ge.trans hh),he,by exact_mod_cast hp⟩

end Details

end Manuscript

#print axioms Manuscript.Details.next_free
#print axioms Manuscript.Details.hit_count
#print axioms Manuscript.Details.hit_count_iff
#print axioms Manuscript.Details.arrival_time

