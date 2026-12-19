import checks.TestsAtRanks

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

def amount (F : Outcome → Mark → Mark → ℝ) (o : Outcome) (p q : Mark) :=
  ENNReal.ofReal (F o p q)

lemma amount_meas {F : Outcome → Mark → Mark → ℝ} (h : BorelValue F) :
    BorelValue (amount F) := Measurable.ennreal_ofReal h

def successes (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target)
    (o : Outcome) (p q : Mark) := bothHit U a d μ B K H o.2 o.1 p q

lemma successes_meas (a d μ B K H) (hj : 1 ≤ U.j) :
    BorelValue (successes U a d μ B K H) :=
  mflag ((measurableSet_lt measurable_snd.fst.fst measurable_snd.snd.fst).inter
    ((mhit _ _ _ _ _ _ hj measurable_fst.fst measurable_fst.snd measurable_snd.fst).inter
      (mhit _ _ _ _ _ _ hj measurable_fst.fst measurable_fst.snd measurable_snd.snd)))

variable {D₀ : Set World}

lemma twice_now (h : ∀ᵐ w ∂base a, TwoPaths a d μ U.j w p q)
    (he : ∀ w ∈ D₀, approvals U a d μ B K (mark a (mark a w p) q,c) p q) :
    twice a p q D₀ (atCoins (amount (massNow U a d μ)) c) =
      atCut U a d μ B K c p q D₀ := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with w hw
  have hh : (w ∈ D₀ ∧ together U a d μ B K c p q w) ↔ w ∈ D₀ :=
    and_iff_left_of_imp (he w)
  simp only [atCoins,amount,massNow_insert hw,hh]

lemma twice_end (he : ∀ w ∈ D₀, approvals U a d μ B K (mark a (mark a w p) q,c) p q) :
    twice a p q D₀ (atCoins (amount (lastMass U a d μ)) c) =
      atEnd U a d μ B K c p q D₀ := by
  refine lintegral_congr fun w => ?_
  have hh : (w ∈ D₀ ∧ together U a d μ B K c p q w) ↔ w ∈ D₀ :=
    and_iff_left_of_imp (he w)
  rw [hh]
  rfl

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.amount_meas
#print axioms StableHeat.Cut.Ranked.successes_meas
#print axioms StableHeat.Cut.Ranked.twice_now
#print axioms StableHeat.Cut.Ranked.twice_end

