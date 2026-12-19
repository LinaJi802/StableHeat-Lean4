import checks.ChargesAtArrival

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


variable (hs : Setup a d μ B K H U)
include hs

theorem two_cases_at_arrival (i k l : ℕ) :
    ∀ᵐ o ∂law a, forget (sample a) o ∈ pairEvent U a d μ B K i k l →
      (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | throughArrival a U.j k] o ≤
        rate H a U l * liftValue a (readPair a U.j i k (massNow U a d μ)) o := by
  filter_upwards [late_at_arrival hs i k l,early_at_arrival hs i k l,
    (completion_preserves (sample a)).quasiMeasurePreserving.ae
      (order_at_ranks hs.ha hs.hd.1 μ U.j),
    (completion_preserves (sample a)).quasiMeasurePreserving.ae
      (coins_ok a)] with o hL hS ho hc he
  let v := forget (sample a) o
  let t := readPair a U.j i k (massNow U a d μ) v
  let m := U.massAt a d μ v.1 (slot a U.j k v)
  have ht : 0 ≤ t := (ho i he.1 _).nn
  have hm : 0 ≤ m := (hs.toConditions.gain_pos hc he.2.2.2.2.2).le
  have hm' : m ≤ major a (relax U.H) * Selection.weight a U.j :=
    (hs.toConditions.gain hc he.2.2.2.2.2).2.2
  by_cases hx : 0 ≤ (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) |
      throughArrival a U.j k] o
  · apply rate_of_charge hx ht hm'
    by_cases h : v ∈ shortEvent U a d μ B K H i k l
    · apply early_charge H l ht hm
      exact (hS h).2.1.trans (hS h).2.2
    have hl := hL ⟨he,h⟩
    refine late_charge H l ht hm ?_ hl.2
    intro ht'
    exact (hl.1 ht').trans_eq (congrArg (highRate H * ·) (initial_at_second he))
  exact (le_of_not_ge hx).trans (mul_nonneg (rate_pos ..).le ht)

theorem two_cases (i k l : ℕ) :
    ∀ᵐ o ∂law a, forget (sample a) o ∈ pairEvent U a d μ B K i k l →
      (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | information a U.j k] o ≤
        rate H a U l * liftValue a (readPair a U.j i k (massNow U a d μ)) o := by
  filter_upwards [two_cases_at_arrival hs i k l,joint_at_arrival hs i k] with o ho he
  rw [he]
  exact ho

theorem all_cases :
    ∀ᵐ o ∂law a, ∀ i k l, forget (sample a) o ∈ pairEvent U a d μ B K i k l →
      (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | information a U.j k] o ≤
        rate H a U l * liftValue a (readPair a U.j i k (massNow U a d μ)) o :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => two_cases hs i k l

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.two_cases_at_arrival
#print axioms StableHeat.Cut.Ranked.two_cases
#print axioms StableHeat.Cut.Ranked.all_cases

