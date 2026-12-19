import checks.FutureAfterHistory
import checks.RankEventsKnown
import StableHeat.Counting.Future

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}


def arrival (a : ℝ) (j k : ℕ) (o : Draw a) := clock a j k (forget (sample a) o)

lemma arrival_stops (a j k) : IsStoppingTime (usual a) (arrival a j k) :=
  fun t => augment_adapted (sample a) (histories a) t (candidate_stops a j k t)

@[instance_reducible] def throughArrival (a : ℝ) (j k : ℕ) :=
  (arrival_stops a j k).measurableSpace

def finiteArrival (a : ℝ) (j k : ℕ) : Set (Draw a) := {o | arrival a j k o ≤ ↑(2:ℝ)}

lemma before_arrival (a j k) : information a j k ≤ throughArrival a j k :=
  (stop_known a j k).measurableSpace_mono (arrival_stops a j k) (fun _ => min_le_left ..)

lemma trace_through_two (hd : MeasurableSet[throughArrival a j k] D) :
    MeasurableSet[information a j k] (D ∩ finiteArrival a j k) :=
  (arrival_stops a j k).measurableSet_inter_le (isStoppingTime_const _ 2) D hd

lemma finite_known (a j k) : MeasurableSet[information a j k] (finiteArrival a j k) := by
  simpa only [univ_inter] using trace_through_two
    (show MeasurableSet[throughArrival a j k] univ from MeasurableSet.univ)

theorem incoming_law (a j k) :
    (law a).map (incoming a j k) = (base a).map N := by
  simpa using future_after_history
    (show MeasurableSet[information a j k] univ from MeasurableSet.univ)

theorem independent_incoming (a j k) :
    Indep (information a j k) (MeasurableSpace.comap (incoming a j k) inferInstance) (law a) := by
  rw [Counting.indep_law _ (incoming_meas ..),incoming_law]
  exact fun _ h => future_after_history h

theorem arrival_time (ha : a ∈ Ioo (1:ℝ) 2) (j k : ℕ) :
    ∀ᵐ o ∂law a, (o ∈ finiteArrival a j k ↔ occurs a j k (forget (sample a) o).1) ∧
      (o ∉ finiteArrival a j k → arrival a j k o = ⊤) ∧
      (o ∈ finiteArrival a j k →
        arrival a j k o = ↑(slot a j k (forget (sample a) o)).1 ∧
        incoming a j k o = recent (slot a j k (forget (sample a) o)).1
          (N (forget (sample a) o).1)) := by
  filter_upwards [(completion_preserves (sample a)).quasiMeasurePreserving.ae
    (good_list ha j)] with o ho
  let v := forget (sample a) o
  by_cases hk : occurs a j k v.1
  · have hh : o ∈ finiteArrival a j k := by
      change clock a j k (v.1,v.2) ≤ _
      rw [clock_pick ho.choose_spec hk,← exact_stop ho.choose_spec hk v.2]
      exact clock_two ..
    exact ⟨iff_of_true hh hk,fun hn => (hn hh).elim,fun _ =>
      ⟨clock_pick ho.choose_spec hk v.2,afterRank_eq ho.choose_spec hk v.2⟩⟩
  have he : arrival a j k o = ⊤ := clock_absent ho.choose_spec hk v.2
  have hh : o ∉ finiteArrival a j k := fun h =>
    ne_top_of_le_ne_top WithTop.coe_ne_top h he
  exact ⟨iff_of_false hh hk,fun _ => he,fun h => (hh h).elim⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.arrival_stops
#print axioms StableHeat.Cut.Ranked.before_arrival
#print axioms StableHeat.Cut.Ranked.trace_through_two
#print axioms StableHeat.Cut.Ranked.finite_known
#print axioms StableHeat.Cut.Ranked.incoming_law
#print axioms StableHeat.Cut.Ranked.independent_incoming
#print axioms StableHeat.Cut.Ranked.arrival_time

