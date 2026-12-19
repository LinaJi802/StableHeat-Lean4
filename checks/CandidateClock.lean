import checks.CandidatesByTime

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

def signal (a : ℝ) (j k : ℕ) (t : ℝ) :=
  (seen a j k t).indicator (fun _ => (1:ℝ))

def clock (a : ℝ) (j k : ℕ) (o : Outcome) := alarm (signal a j k) o.1

def byTwo (a : ℝ) (j k : ℕ) (o : Outcome) := min (clock a j k o) ↑(2:ℝ)

lemma signal_pos : 0 < signal a j k t w ↔ w ∈ seen a j k t := by
  by_cases hw : w ∈ seen a j k t
  · rw [signal,indicator_of_mem hw]
    exact iff_of_true zero_lt_one hw
  rw [signal,indicator_of_notMem hw]
  exact iff_of_false (lt_irrefl _) hw

theorem candidate_stops (a j k) : IsStoppingTime (histories a) (clock a j k) := by
  have hm : IsStoppingTime (flow a) (alarm (signal a j k)) :=
    alarm_stops (fun s => measurable_const.indicator (seen_read a j k s))
  exact fun t => read_noise a t (hm t)

theorem through_two_stops (a j k) : IsStoppingTime (histories a) (byTwo a j k) :=
  (candidate_stops a j k).min (isStoppingTime_const _ 2)

lemma clock_le (h : o.1 ∈ seen a j k t) (ht : 0 ≤ t) : clock a j k o ≤ ↑t := by
  by_contra! hh
  obtain ⟨q,hq,hq'⟩ := above_rat.mp hh
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hq
  exact hq' (alarm_lt.mpr ⟨p,ht.trans hp.le,hp',signal_pos.mpr (seen_mono a j k hp.le h)⟩)

lemma clock_insert (hp : atRank a j k (mark a w p) p) (c : Coins) :
    byTwo a j k (mark a w p,c) ≤ ↑p.1 :=
  (min_le_left ..).trans (clock_le (seen_on_insert hp) (positive_time hp.1).le)

lemma clock_two (a j k o) : byTwo a j k o ≤ ↑(2:ℝ) := min_le_right ..

lemma stop_nonnegative (a j k o) : ↑(0:ℝ) ≤ byTwo a j k o :=
  le_min (alarm_nn ..) (WithTop.coe_le_coe.mpr zero_le_two)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.candidate_stops
#print axioms StableHeat.Cut.Ranked.through_two_stops
#print axioms StableHeat.Cut.Ranked.clock_le
#print axioms StableHeat.Cut.Ranked.clock_insert
#print axioms StableHeat.Cut.Ranked.clock_two

