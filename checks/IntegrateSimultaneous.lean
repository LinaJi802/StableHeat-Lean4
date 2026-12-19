import checks.AllRankHistories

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

lemma lift_unit_inter (a) (hm : MeasurableSet E) (hn : MeasurableSet A) :
    (∫ o in forget (sample a) ⁻¹' E, liftValue a (unitEvent A) o ∂law a) =
      (sample a).real (E ∩ A) := by
  have hh : forget (sample a) ⁻¹' E =ᵐ[law a] forget (sample a) ⁻¹' E := .rfl
  rw [lift_integral (unit_meas hn) hm hh,← integral_indicator hm,← unit_inter,unit_mean _ (hm.inter hn)]

variable (hs : Setup a d μ B K H U)
include hs

/-- Integrate the pointwise conditional estimate, then use both steps of
optional sampling on the very same event. -/
theorem one_class (i k l : ℕ) :
    (sample a).real (pairEvent U a d μ B K i k l ∩ joined U a d μ B K H i k) ≤
      rate H a U l * ∫ o in pairEvent U a d μ B K i k l, finished U a d μ B K i o ∂sample a := by
  let D := forget (sample a) ⁻¹' pairEvent U a d μ B K i k l
  let Z := liftValue a (readPair a U.j i k (massNow U a d μ))
  let J := liftValue a (unitEvent (joined U a d μ B K H i k))
  have hd := class_known hs.ha U d μ B K i k l
  have hm : MeasurableSet D := information_le a U.j k _ hd
  have hj := joined_meas a d μ B K H i k hs.hj
  have hi : IntegrableOn Z D (law a) := by
    rw [← integrable_indicator_iff hm]
    unfold D Z
    rw [← lift_indicator]
    exact lift_integrable (now_int hs i k (class_early U a d μ B K l) (fun _ _ _ h => h.2))
  have h : (∫ o in D, (law a)[J | throughArrival a U.j k] o ∂law a) ≤
      ∫ o in D, rate H a U l * Z o ∂law a := by
    refine integral_mono_ae integrable_condExp.integrableOn (hi.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae (all_arrivals hs),ae_restrict_mem hm] with o ho hD
    exact ((ho i).2.2 k l hD).1
  have hh : D =ᵐ[law a] forget (sample a) ⁻¹' pairEvent U a d μ B K i k l := .rfl
  rw [setIntegral_condExp (through_le a U.j k) (lift_integrable (unit_int a hj))
      (before_arrival a U.j k _ hd),
    lift_unit_inter a (class_meas ..) hj,integral_const_mul,
    lift_integral (readPair_meas a U.j i k (massNow_read U a d μ).borel) (class_meas ..) hh,
    ← integral_indicator (class_meas ..)] at h
  rw [← optional_for_sum hs i k l]
  exact h

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.lift_unit_inter
#print axioms StableHeat.Cut.Ranked.one_class

