import checks.ConditionalRankIdentity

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

lemma class_meas (U a d μ B K i k l) : MeasurableSet (pairEvent U a d μ B K i k l) :=
  positions_meas _ _ _ _ (class_early ..).borel

lemma short_meas (U a d μ B K H i k l) : MeasurableSet (shortEvent U a d μ B K H i k l) :=
  positions_meas _ _ _ _ (close_early ..).borel

variable (hs : Setup a d μ B K H U)
include hs

/-- Both equalities for the original rank event. The first branch stops at its own
endpoint whenever the second time is later. -/
theorem optional_chain (i k l : ℕ) :
    let D := forget (sample a) ⁻¹' pairEvent U a d μ B K i k l
    let M := liftValue a (readPair a U.j i k (massNow U a d μ))
    let Z := liftValue a (finished U a d μ B K i)
    (∫ o in D, M o ∂law a) =
      (∫ o in D, (law a)[Z | information a U.j k] o ∂law a) ∧
    (∫ o in D, (law a)[Z | information a U.j k] o ∂law a) =
      ∫ o in D, Z o ∂law a := by
  dsimp only
  have hd := class_known hs.ha U d μ B K i k l
  refine ⟨?_,setIntegral_condExp (information_le a U.j k) (lift_integrable (finished_int hs i)) hd⟩
  have hm := information_le a U.j k _ hd
  rw [← integral_indicator hm,← integral_indicator hm,← lift_indicator]
  exact integral_congr_ae (optional_indicator hs i k (class_early U a d μ B K l)
    (fun _ _ _ h => h.2))

lemma optional_for_sum (i k l : ℕ) :
    (∫ o, valued a U.j i k (inClass U a d μ B K l) (massNow U a d μ) o ∂sample a) =
      ∫ o in pairEvent U a d μ B K i k l, finished U a d μ B K i o ∂sample a := by
  have h := optional_chain hs i k l
  have he := h.1.trans h.2
  have hm := class_meas U a d μ B K i k l
  have hd : forget (sample a) ⁻¹' pairEvent U a d μ B K i k l =ᵐ[law a]
      forget (sample a) ⁻¹' pairEvent U a d μ B K i k l := .rfl
  rw [lift_integral (readPair_meas a U.j i k (massNow_read U a d μ).borel) hm hd,
    lift_integral (finished_meas U a d μ B K i) hm hd] at he
  rw [← he,← integral_indicator hm]
  rfl

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.class_meas
#print axioms StableHeat.Cut.Ranked.short_meas
#print axioms StableHeat.Cut.Ranked.optional_chain
#print axioms StableHeat.Cut.Ranked.optional_for_sum

