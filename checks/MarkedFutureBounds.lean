import checks.InsertedProduct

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
    (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) (h : TwoPaths a d μ U.j w p q)
    (hh : closeClass U a d μ B K H l (mark a (mark a w p) q,c) p q)
include hs hc h hh

lemma short_cap :
    (∫⁻ v, futureProduct H a d p q l (observed a d μ U.j p q w) v ∂base a) ≤
      ENNReal.ofReal (exp 1) *
        amount (pairCapital U a d μ) (mark a (mark a w p) q,c) p q := by
  have ht := close_means_apart (x := p.2.1) (y := q.2.1) hh.2.1.1 (sub_nonneg.mpr h.ht.le) hh.1
  have he := short_budget hs.ha hs.hd.1 h.ordered (h.later_bound hs hc hh.2.2.2).1 H ht
  rw [amount,capital_insert h,← ENNReal.ofReal_mul (exp_pos 1).le]
  exact he.cap

lemma short_cost :
    (∫⁻ v, demand H a d U.j p q l (observed a d μ U.j p q w) v ∂base a) ≤
      ENNReal.ofReal (pauseFactor H l) *
        ∫⁻ v, futureProduct H a d p q l (observed a d μ U.j p q w) v ∂base a := by
  have ht := close_means_apart (x := p.2.1) (y := q.2.1) hh.2.1.1 (sub_nonneg.mpr h.ht.le) hh.1
  have hv := (h.later_bound hs hc hh.2.2.2).1
  have he := short_budget hs.ha hs.hd.1 h.ordered hv H ht
  have hi := undo_charge H l (charge_short hs.ha hs.hd.1 h.ordered hv hs.hj hh.1 ht)
  let E := requisite H a d p.2.1 q.2.1 (q.1-p.1) U.j l
    (stopped a d μ U.j p q w) (laterSeed a d μ U.j w p q)
  have hm : MeasurableSet E := requisite_read _ _ _ _ _ _ _ _ measurable_const
    measurable_const measurable_id'
  change (∫⁻ v, flag (v ∈ E) ∂base a) ≤ ENNReal.ofReal (pauseFactor H l) *
    ∫⁻ v, ENNReal.ofReal (shortValue H a d p.2.1 q.2.1 l
      (stopped a d μ U.j p q w) (laterSeed a d μ U.j w p q) v) ∂base a
  rw [flag_integral (I := fun v => v ∈ E) _ hm,ofPred_mem_eq,
    ← ofReal_integral_eq_lintegral_ofReal he.int he.nn,
    ← ENNReal.ofReal_mul (pauseFactor_pos H l).le]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (mul_nonneg (pauseFactor_pos H l).le (integral_nonneg_of_ae he.nn))).mpr hi

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.short_cap
#print axioms StableHeat.Cut.Ranked.short_cost

