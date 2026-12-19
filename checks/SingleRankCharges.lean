import checks.SingleInsertionHistory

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

def successAt (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i : ℕ) :=
  {o | rankHit U a d μ B K H i o}

lemma successAt_meas (a d μ B K H i) (hj : 1 ≤ U.j) :
    MeasurableSet (successAt U a d μ B K H i) := mrankHit _ _ _ _ _ _ _ hj

lemma inserted_unit (U a d μ B K H i) (o : Outcome) :
    ENNReal.ofReal (unitEvent (successAt U a d μ B K H i) o) =
      flag (occurs a U.j i o.1) * point U a d μ B K H o.2 o.1 (pick a U.j i o.1) := by
  rw [Concentration.point,← flag_and]
  change _ = flag (o ∈ successAt U a d μ B K H i)
  by_cases he : o ∈ successAt U a d μ B K H i
  · rw [unitEvent,indicator_of_mem he,yes he,ENNReal.ofReal_one]
  rw [unitEvent,indicator_of_notMem he,no he,ENNReal.ofReal_zero]

variable (hs : Setup a d μ B K H U)
include hs

theorem one_paid (hA : Trace a U.j i A) :
    (∫⁻ o in A, ENNReal.ofReal (finished U a d μ B K i o) ∂sample a) =
      ∫⁻ o in A, ENNReal.ofReal (initialClaim U a d μ B K i o) ∂sample a := by
  rw [insertion_one hs.ha hA.meas (finished_meas ..) (Concentration.mpay U a d μ B K)
      (i := i) (j := U.j) (fun o => ofReal_rank U a d μ B K i o (earned a d μ U.j)),
    insertion_one hs.ha hA.meas (initialClaim_meas ..) (maccount U a d μ B K)
      (i := i) (j := U.j) (fun o => ofReal_rank U a d μ B K i o (U.massAt a d μ))]
  refine lintegral_congr_ae ?_
  filter_upwards [in_range] with c hc
  exact lintegral_congr fun p => on_paid hs hc (one_past hA c p)

theorem one_hit (hA : Trace a U.j i A) :
    let m := ∫⁻ o in A, ENNReal.ofReal (initialClaim U a d μ B K i o) ∂sample a
    (∫⁻ o in A, ENNReal.ofReal (unitEvent (successAt U a d μ B K H i) o) ∂sample a) ∈
      Icc (ENNReal.ofReal (lowRate H) * m) (ENNReal.ofReal (highRate H) * m) := by
  dsimp only
  rw [insertion_one hs.ha hA.meas (unit_meas (successAt_meas _ _ _ _ _ _ _ hs.hj))
      (fun c => mpoint _ _ _ _ _ _ c hs.hj) (inserted_unit U a d μ B K H i),
    insertion_one hs.ha hA.meas (initialClaim_meas ..) (maccount U a d μ B K)
      (i := i) (j := U.j) (fun o => ofReal_rank U a d μ B K i o (U.massAt a d μ))]
  simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> apply lintegral_mono_ae <;> filter_upwards [in_range] with c hc <;>
    apply lintegral_mono <;> intro p
  · exact (on_success hs hc (one_past hA c p)).1
  exact (on_success hs hc (one_past hA c p)).2

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.successAt_meas
#print axioms StableHeat.Cut.Ranked.inserted_unit
#print axioms StableHeat.Cut.Ranked.one_paid
#print axioms StableHeat.Cut.Ranked.one_hit

