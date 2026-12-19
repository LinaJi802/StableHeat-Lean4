import checks.FiniteCandidateHistory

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


lemma finite_iff_live (ha : a ∈ Ioo (1:ℝ) 2) (j k) :
    ∀ᵐ o ∂law a, o ∈ finiteArrival a j k ↔ arrival a j k o ≠ ⊤ := by
  filter_upwards [arrival_time ha j k] with o ho
  exact ⟨fun h => ne_top_of_le_ne_top WithTop.coe_ne_top h,
    fun h => not_not.mp (fun he => h (ho.2.1 he))⟩

theorem future_at_actual_time (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : MeasurableSet[throughArrival a j k] D) :
    ((law a).restrict (D ∩ {o | arrival a j k o ≠ ⊤})).map
      (fun o => recent (slot a j k (forget (sample a) o)).1 (N (forget (sample a) o).1)) =
      law a (D ∩ {o | arrival a j k o ≠ ⊤}) • (base a).map N := by
  have he : D ∩ {o | arrival a j k o ≠ ⊤} =ᵐ[law a] D ∩ finiteArrival a j k := by
    filter_upwards [finite_iff_live ha j k] with o ho
    exact and_congr Iff.rfl ho.symm
  rw [Measure.restrict_congr_set he,measure_congr he]
  refine Eq.trans (Measure.map_congr ?_) (conditional_future hd)
  have hm := information_le a j k _ (trace_through_two hd)
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (arrival_time ha j k)] with o ho hu
  exact (hu.2.2 ho.2).2.symm

theorem all_arrival_times (ha : a ∈ Ioo (1:ℝ) 2) (j) :
    ∀ᵐ o ∂law a, ∀ k,
      (arrival a j k o = ⊤ ↔ ¬ occurs a j k (forget (sample a) o).1) ∧
      (occurs a j k (forget (sample a) o).1 →
        arrival a j k o = ↑(slot a j k (forget (sample a) o)).1 ∧
        incoming a j k o = recent (slot a j k (forget (sample a) o)).1
          (N (forget (sample a) o).1)) := by
  refine ae_all_iff.mpr fun k => ?_
  filter_upwards [arrival_time ha j k,finite_iff_live ha j k] with o ho hl
  exact ⟨⟨fun he hh => hl.mp (ho.1.mpr hh) he,fun hh => ho.2.1 (mt ho.1.mp hh)⟩,
    fun hh => ho.2.2 (ho.1.mpr hh)⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.finite_iff_live
#print axioms StableHeat.Cut.Ranked.future_at_actual_time
#print axioms StableHeat.Cut.Ranked.all_arrival_times

