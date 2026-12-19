import checks.CasesAtRanks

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


lemma lift_full (a) (hm : Measurable X) :
    (∫ o, liftValue a X o ∂law a) = ∫ o, X o ∂sample a := by
  have hh : (univ : Set (Draw a)) =ᵐ[law a] forget (sample a) ⁻¹' univ := .rfl
  simpa only [Measure.restrict_univ] using lift_integral hm MeasurableSet.univ hh


variable (hs : Setup a d μ B K H U)
include hs

/-- One full measure event, with no choice of exceptional sets depending on
the rank, the comparison partner or the distance shell. -/
theorem all_histories :
    ∀ᵐ o ∂law a, ∀ i,
      ((law a)[liftValue a (unitEvent (successAt U a d μ B K H i)) |
        information a U.j i] o ∈
      Icc (lowRate H * liftValue a (initialClaim U a d μ B K i) o)
        (highRate H * liftValue a (initialClaim U a d μ B K i) o)) ∧
      ((law a)[liftValue a (finished U a d μ B K i) | information a U.j i] o =
        liftValue a (initialClaim U a d μ B K i) o) ∧
      ∀ k l, forget (sample a) o ∈ pairEvent U a d μ B K i k l →
        (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | information a U.j k] o ≤
          rate H a U l * liftValue a (readPair a U.j i k (massNow U a d μ)) o ∧
        ((law a)[liftValue a (finished U a d μ B K i) | information a U.j k] o =
          liftValue a (readPair a U.j i k (massNow U a d μ)) o) := by
  refine ae_all_iff.mpr fun i => ?_
  refine (single_conditional hs i).and ((paid_conditional hs i).and ?_)
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
  filter_upwards [all_cases hs,
    optional_indicator hs i k (class_early U a d μ B K l) (fun _ _ _ h => h.2)] with o ho hi he
  refine ⟨ho i k l he,?_⟩
  unfold pairEvent at he
  unfold liftValue valued at hi
  rw [indicator_of_mem he,indicator_of_mem (mem_preimage.mpr he)] at hi
  exact hi.symm

/-- The success bounds use the untruncated candidate times. The optional
sampling identity on the last line uses the clock truncated at time two. -/
theorem all_arrivals :
    ∀ᵐ o ∂law a, ∀ i,
      ((law a)[liftValue a (unitEvent (successAt U a d μ B K H i)) |
        throughArrival a U.j i] o ∈
      Icc (lowRate H * liftValue a (initialClaim U a d μ B K i) o)
        (highRate H * liftValue a (initialClaim U a d μ B K i) o)) ∧
      ((law a)[liftValue a (finished U a d μ B K i) | throughArrival a U.j i] o =
        liftValue a (initialClaim U a d μ B K i) o) ∧
      ∀ k l, forget (sample a) o ∈ pairEvent U a d μ B K i k l →
        (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | throughArrival a U.j k] o ≤
          rate H a U l * liftValue a (readPair a U.j i k (massNow U a d μ)) o ∧
        ((law a)[liftValue a (finished U a d μ B K i) | information a U.j k] o =
          liftValue a (readPair a U.j i k (massNow U a d μ)) o) := by
  have hi (i) := full_conditional hs.ha U.j i (unitEvent (successAt U a d μ B K H i))
    (fun o ho => indicator_of_notMem
      (show o ∉ successAt U a d μ B K H i from fun he => ho he.1) _)
  have hf (i) := full_conditional hs.ha U.j i (finished U a d μ B K i)
    (fun o ho => indicator_of_notMem
      (show o ∉ singleAccepted U a d μ B K i from fun he => ho he.1) _)
  have hp i := ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => two_cases_at_arrival hs i k l
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [all_histories hs,hi i,hf i,hp i] with o ho hᵢ hff hₚ
  rw [← hᵢ,← hff]
  refine ⟨(ho i).1,(ho i).2.1,fun k l he => ?_⟩
  exact ⟨hₚ k l he,((ho i).2.2 k l he).2⟩

lemma paid_mean_by_conditioning (i) :
    (∫ o, finished U a d μ B K i o ∂sample a) =
      ∫ o, initialClaim U a d μ B K i o ∂sample a := by
  have he : (law a)[liftValue a (finished U a d μ B K i) | throughArrival a U.j i] =ᵐ[law a]
      liftValue a (initialClaim U a d μ B K i) :=
    (all_arrivals hs).mono fun _ h => (h i).2.1
  have hv := integral_congr_ae he
  rw [integral_condExp (through_le a U.j i),lift_full a (finished_meas ..),
    lift_full a (initialClaim_meas ..)] at hv
  exact hv

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.lift_full
#print axioms StableHeat.Cut.Ranked.all_histories
#print axioms StableHeat.Cut.Ranked.all_arrivals
#print axioms StableHeat.Cut.Ranked.paid_mean_by_conditioning

