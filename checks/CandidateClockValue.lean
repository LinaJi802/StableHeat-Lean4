import checks.CandidateClock

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

variable (h : Candidates a j w S)
include h

lemma seen_iff (k t) : w ∈ seen a j k t ↔ occurs a j k w ∧ (pick a j k w).1 ≤ t := by
  change collect a j k w (fun p => flag (p.1 ≤ t) * 1) ≠ 0 ↔ _
  rw [h.collect_pick k]
  by_cases ho : occurs a j k w
  · by_cases ht : (pick a j k w).1 ≤ t <;> simp [flag,ho,ht]
  simp [flag,ho]

lemma clock_pick (hk : occurs a j k w) (c : Coins) :
    clock a j k (w,c) = ↑(pick a j k w).1 := by
  obtain ⟨p,hp,hi⟩ := (h.occurs_iff k).mp hk
  have ht : 0 ≤ (pick a j k w).1 := by rw [h.pick_eq hp hi];exact (positive_time (h.hit hp)).le
  refine le_antisymm (clock_le ((seen_iff h _ _).mpr ⟨hk,le_rfl⟩) ht) ?_
  by_contra! hn
  obtain ⟨q,_,hq,hh⟩ := alarm_lt.mp hn
  exact hq.not_ge ((seen_iff h _ _).mp (signal_pos.mp hh)).2

theorem clock_absent (hk : ¬ occurs a j k w) (c : Coins) : clock a j k (w,c) = ⊤ := by
  apply alarm_never
  exact fun r _ => le_of_not_gt fun hh => hk ((seen_iff h _ _).mp (signal_pos.mp hh)).1

theorem exact_stop (hk : occurs a j k w) (c : Coins) :
    byTwo a j k (w,c) = ↑(pick a j k w).1 := by
  rw [byTwo,clock_pick h hk]
  refine min_eq_left (WithTop.coe_le_coe.mpr ?_)
  obtain ⟨p,hp,hi⟩ := (h.occurs_iff k).mp hk
  rw [h.pick_eq hp hi]
  exact (box_time (h.hit hp).1).2

theorem clock_iff (k) (t : ℝ) (c : Coins) :
    byTwo a j k (w,c) ≤ ↑t ↔ w ∈ seen a j k t ∨ 2 ≤ t := by
  rw [byTwo,min_le_iff,WithTop.coe_le_coe,seen_iff h]
  by_cases hk : occurs a j k w
  · rw [clock_pick h hk,WithTop.coe_le_coe,and_iff_right hk]
  simp [clock_absent h hk,hk]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.seen_iff
#print axioms StableHeat.Cut.Ranked.clock_pick
#print axioms StableHeat.Cut.Ranked.clock_absent
#print axioms StableHeat.Cut.Ranked.exact_stop
#print axioms StableHeat.Cut.Ranked.clock_iff

