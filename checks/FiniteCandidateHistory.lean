import checks.CandidateIndependence
import checks.LongCaseRanks
import checks.ShortConditionalRanks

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


lemma through_le (a j k) : throughArrival a j k ≤ inferInstanceAs (MeasurableSpace (Draw a)) :=
  (arrival_stops a j k).measurableSpace_le

/-- Independence tested against the full sigma field at the untruncated
candidate time, on occurrence of that candidate. -/
theorem conditional_future (hd : MeasurableSet[throughArrival a j k] D) :
    ((law a).restrict (D ∩ finiteArrival a j k)).map (incoming a j k) =
      law a (D ∩ finiteArrival a j k) • (base a).map N := by
  have hh := (Counting.indep_law _ (incoming_meas ..)).mp (independent_incoming a j k)
    _ (trace_through_two hd)
  rwa [incoming_law] at hh

theorem truncate_history (a j k) (X : Draw a → ℝ) :
    (law a)[X | information a j k] =ᵐ[(law a).restrict (finiteArrival a j k)]
      (law a)[X | throughArrival a j k] := by
  apply condExp_ae_eq_restrict_of_measurableSpace_eq_on (information_le a j k)
    (arrival_stops a j k).measurableSpace_le (finite_known ..)
  intro A
  refine ⟨before_arrival a j k _,fun h => ?_⟩
  have hh := trace_through_two h
  rw [inter_eq_left.mpr inter_subset_left] at hh
  exact hh

lemma full_conditional (ha : a ∈ Ioo (1:ℝ) 2) (j k) (X : Outcome → ℝ)
    (hx : ∀ o, ¬ occurs a j k o.1 → X o = 0) :
    (law a)[liftValue a X | information a j k] =ᵐ[law a]
      (law a)[liftValue a X | throughArrival a j k] := by
  have hs := finite_known a j k
  have hm := information_le a j k _ hs
  have h₀ : liftValue a X =ᵐ[(law a).restrict (finiteArrival a j k)ᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae (arrival_time ha j k),ae_restrict_mem hm.compl] with o ho he
    exact hx _ (mt ho.1.mpr he)
  have h₁ := condExp_ae_eq_restrict_zero hs.compl h₀
  have h₂ := condExp_ae_eq_restrict_zero (before_arrival a j k _ hs.compl) h₀
  filter_upwards [(ae_restrict_iff' hm).mp (truncate_history a j k (liftValue a X)),
    (ae_restrict_iff' hm.compl).mp (h₁.trans h₂.symm)] with o hv hu
  exact (em _).elim hv hu

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.conditional_future
#print axioms StableHeat.Cut.Ranked.truncate_history
#print axioms StableHeat.Cut.Ranked.full_conditional

