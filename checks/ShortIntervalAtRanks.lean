import checks.MarkedFutureBounds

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

theorem product_bound (l : ℕ) :
    AtRanks a U.j (closeClass U a d μ B K H l) (amount (testedPair U a d μ H l))
      (amount (pairCapital U a d μ)) (ENNReal.ofReal (exp 1)) := by
  refine lift_pair hs.ha hs.hd.1 (μ := μ) (close_early ..)
    (amount_meas (tested_meas ..)) (amount_meas (pairCapital_read ..).borel)
    ENNReal.ofReal_ne_top ?_
  intro p q c D hc _ hq _ h hD hn hh
  obtain ⟨w,hw⟩ := hn
  rw [twice_product hs.hj hq (hh w hw).1 h hD,twice,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with v hv
  by_cases he : v ∈ D
  · rw [yes he,one_mul,one_mul]
    exact short_cap hs hc hv (hh v he)
  rw [no he,zero_mul,zero_mul,mul_zero]

theorem short_bound (l : ℕ) :
    AtRanks a U.j (closeClass U a d μ B K H l) (successes U a d μ B K H)
      (amount (testedPair U a d μ H l)) (ENNReal.ofReal (pauseFactor H l)) := by
  refine lift_pair hs.ha hs.hd.1 (μ := μ) (close_early ..)
    (successes_meas _ _ _ _ _ _ hs.hj) (amount_meas (tested_meas ..))
    ENNReal.ofReal_ne_top ?_
  intro p q c D hc _ hq ht h hD hn hh
  obtain ⟨w,hw⟩ := hn
  rw [twice_product hs.hj hq (hh w hw).1 h hD,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he := future_weighted (positive_time hq).le (I := fun w => w ∈ D) hD
    (observed_past a d μ U.j p q) (demand_meas H a d U.j p q l)
  refine le_trans (lintegral_mono_ae ?_) (he.trans_le (lintegral_mono_ae ?_))
  · filter_upwards [h] with v hv
    by_cases hb : p.1 < q.1 ∧ hit U a d μ B K H c (mark a (mark a v p) q) p ∧
        hit U a d μ B K H c (mark a (mark a v p) q) q
    · rw [atCoins,successes,bothHit,yes hb]
      exact mul_le_mul' le_rfl (yes (hv.needs hs.hj l hb.2.1 hb.2.2)).symm.le
    rw [atCoins,successes,bothHit,no hb,mul_zero]
    exact zero_le
  filter_upwards [h] with v hv
  by_cases hh' : v ∈ D
  · rw [yes hh',one_mul,one_mul]
    exact short_cost hs hc hv (hh v hh')
  rw [no hh',zero_mul,zero_mul,mul_zero]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.product_bound
#print axioms StableHeat.Cut.Ranked.short_bound

