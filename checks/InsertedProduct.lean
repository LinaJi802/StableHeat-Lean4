import checks.OptionalComparisonAtRanks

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

def pairCapital (U : Rule) (a d : ℝ) (μ : State) (o : Outcome) (p q : Mark) :=
  massNow U a d μ o p q * newMass U a d μ o p q

lemma pairCapital_read (U a d μ) : EarlyValue a (pairCapital U a d μ) := by
  refine ⟨Measurable.mul (massNow_read U a d μ).borel (newMass_read U a d μ).borel,?_⟩
  intro o p q r hp hq
  unfold pairCapital
  rw [(massNow_read U a d μ).fixed o p q r hp hq,(newMass_read U a d μ).fixed o p q r hp hq]

lemma capital_insert (h : TwoPaths a d μ U.j w p q) (c : Coins) :
    pairCapital U a d μ (mark a (mark a w p) q,c) p q =
      net (stopped a d μ U.j p q w) * net (laterSeed a d μ U.j w p q) := by
  rw [pairCapital,massNow_insert h,newMass_insert h]

def futureProduct (H : Target) (a d : ℝ) (p q : Mark) (l : ℕ) (V : TwoSeeds) (w : World) :=
  ENNReal.ofReal (shortValue H a d p.2.1 q.2.1 l V.1 V.2 w)

lemma futureProduct_meas (H a d p q l) : Measurable (uncurry (futureProduct H a d p q l)) :=
  (short_meas H a d l measurable_fst.fst measurable_fst.snd
    measurable_const measurable_const measurable_snd).ennreal_ofReal

variable {D₀ : Set World}

theorem twice_product (hj : 1 ≤ U.j) (hq : eligible a U.j q) (hc : q.1-p.1 < H.pause l)
    (h : ∀ᵐ w ∂base a, TwoPaths a d μ U.j w p q) (hD : MeasurableSet[flow a q.1] D₀) (c : Coins) :
    twice a p q D₀ (atCoins (amount (testedPair U a d μ H l)) c) =
      ∫⁻ w, flag (w ∈ D₀) * (∫⁻ v, futureProduct H a d p q l
        (observed a d μ U.j p q w) v ∂base a) ∂base a := by
  refine Eq.trans ?_ (future_weighted (positive_time hq).le (I := fun w => w ∈ D₀) hD
    (observed_past a d μ U.j p q) (futureProduct_meas ..))
  refine lintegral_congr_ae ?_
  filter_upwards [h] with w hw
  rw [atCoins,amount,tested_insert hw hj hc]
  rfl

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.pairCapital_read
#print axioms StableHeat.Cut.Ranked.capital_insert
#print axioms StableHeat.Cut.Ranked.futureProduct_meas
#print axioms StableHeat.Cut.Ranked.twice_product

