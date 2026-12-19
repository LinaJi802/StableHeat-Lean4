import checks.TwoMassReadings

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

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable (hs : Setup a d μ B K H U)
include hs

lemma optional_pair (hi : Early a I) (he : ∀ o p q, I o p q → approvals U a d μ B K o p q)
    (hA : Trace a U.j k A) (i : ℕ) :
    (∫⁻ o in A, selectedValue a U.j i k I (amount (massNow U a d μ)) o ∂sample a) =
    ∫⁻ o in A, selectedValue a U.j i k I (amount (lastMass U a d μ)) o ∂sample a := by
  have hm := amount_meas (massNow_read U a d μ).borel
  have hn := amount_meas (lastMass_meas U a d μ)
  have helper {p q c} {D : Set World} (hq : eligible a U.j q) (ht : p.1 < q.1)
      (h : ∀ᵐ w ∂base a, TwoPaths a d μ U.j w p q) (hD : MeasurableSet[flow a q.1] D)
      (hh : ∀ w ∈ D, I (mark a (mark a w p) q,c) p q) :
      twice a p q D (atCoins (amount (massNow U a d μ)) c) =
        twice a p q D (atCoins (amount (lastMass U a d μ)) c) := by
    have hb := fun w hw => he _ _ _ (hh w hw)
    rw [twice_now h hb,twice_end hb,transfer_end hs hq ht h hD]
  have h₁ : AfterInsertion a d μ U.j I (amount (massNow U a d μ))
      (amount (lastMass U a d μ)) 1 := by
    intro p q c D _ _ hq ht h hD _ hh
    rw [one_mul,helper hq ht h hD hh]
  have h₂ : AfterInsertion a d μ U.j I (amount (lastMass U a d μ))
      (amount (massNow U a d μ)) 1 := by
    intro p q c D _ _ hq ht h hD _ hh
    rw [one_mul,helper hq ht h hD hh]
  exact le_antisymm
    ((lift_pair hs.ha hs.hd.1 hi hm hn ENNReal.one_ne_top h₁ hA).trans_eq (one_mul _))
    ((lift_pair hs.ha hs.hd.1 hi hn hm ENNReal.one_ne_top h₂ hA).trans_eq (one_mul _))

theorem pair_bound (l : ℕ) :
    AtRanks a U.j (inClass U a d μ B K l) (successes U a d μ B K H)
      (amount (massNow U a d μ)) (fee H a U (grid l)) := by
  refine lift_pair hs.ha hs.hd.1 (μ := μ) (class_early ..) (successes_meas _ _ _ _ _ _ hs.hj)
    (amount_meas (massNow_read ..).borel) (fee_finite H a U (grid l)) ?_
  intro p q c D hc _ hq ht h hD hn hh
  obtain ⟨w,hw⟩ := hn
  have hr := (hh w hw).1.1
  rw [twice_now (B := B) (K := K) h (fun w hw => (hh w hw).2)]
  exact at_second_by_exit hs hq ht h hD hc hr

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.optional_pair
#print axioms StableHeat.Cut.Ranked.pair_bound

