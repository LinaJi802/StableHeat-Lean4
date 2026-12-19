import checks.CompleteTrace
import checks.StoppedRain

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


open Manuscript.Details (random_recent stopped_rain)

def afterRank (a : ℝ) (j k : ℕ) (o : Outcome) :=
  recent (atRankTime a j k o) (N o.1)

lemma afterRank_meas (a j k) : Measurable (afterRank a j k) :=
  random_recent measurable_fst (clock_meas a j k)

lemma afterRank_eq (h : Candidates a j w S) (hk : occurs a j k w) (c : Coins) :
    afterRank a j k (w,c) = recent (pick a j k w).1 (N w) := by
  have hh : atRankTime a j k (w,c) = (pick a j k w).1 :=
    WithTop.coe_injective (by rw [clock_coe,exact_stop h hk])
  rw [afterRank,hh]

theorem future_section (hA : Trace a j k A) (c : Coins) :
    ((base a).restrict {w | (w,c) ∈ A}).map (fun w => afterRank a j k (w,c)) =
      base a {w | (w,c) ∈ A} • (base a).map N := by
  let D := {w | (w,c) ∈ A}
  let τ := fun w => byTwo a j k (w,c)
  have ht : IsStoppingTime (flow a) τ := fun t => (through_two_stops a j k t).2 c
  have hh (t : ℝ) : MeasurableSet[flow a t] (D ∩ {w | τ w ≤ ↑t}) := by
    have hv : MeasurableSet[flow a t] (D ∩ {w | atRankTime a j k (w,c) ≤ t}) :=
      ((hA.past t).2 c)
    simpa only [← WithTop.coe_le_coe (α := ℝ),clock_coe,τ] using hv
  have hd : MeasurableSet[ht.measurableSpace] D := by
    refine ⟨le_iSup (fun t => flow a t) (2:ℝ) _ ?_,hh⟩
    have he : {w | τ w ≤ ↑(2:ℝ)} = univ := eq_univ_of_forall fun w => clock_two ..
    simpa only [he,inter_univ] using hh 2
  have he : (fun w => afterRank a j k (w,c)) =
      fun w => recent ((τ w).untopD 0) (N w) := by
    funext w
    simp only [afterRank,τ,← clock_coe,WithTop.untopD_coe]
  rw [he]
  exact stopped_rain ht hd fun _ _ =>
    ⟨stop_nonnegative ..,ne_top_of_le_ne_top WithTop.coe_ne_top (clock_two ..)⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.afterRank_meas
#print axioms StableHeat.Cut.Ranked.afterRank_eq
#print axioms StableHeat.Cut.Ranked.future_section

