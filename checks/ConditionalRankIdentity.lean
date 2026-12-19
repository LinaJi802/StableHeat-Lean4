import checks.RankedStopIntegrable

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

lemma lift_indicator (a) (E : Set Outcome) (X : Outcome → ℝ) :
    liftValue a (E.indicator X) =
      (forget (sample a) ⁻¹' E).indicator (liftValue a X) := by
  ext o
  by_cases he : forget (sample a) o ∈ E <;> simp [liftValue,he]

lemma conditional_on_event (hi : Integrable X (sample a))
    (hE : MeasurableSet[information a j k] (forget (sample a) ⁻¹' E)) :
    (law a)[liftValue a (E.indicator X) | information a j k] =ᵐ[law a]
      (forget (sample a) ⁻¹' E).indicator
        ((law a)[liftValue a X | information a j k]) := by
  rw [lift_indicator]
  exact condExp_indicator (lift_integrable hi) hE

variable (hs : Setup a d μ B K H U)
include hs

theorem optional_ae (i k : ℕ) (hi : Early a I)
    (he : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    liftValue a (valued a U.j i k I (massNow U a d μ)) =ᵐ[law a]
      (law a)[liftValue a (valued a U.j i k I (lastMass U a d μ)) | information a U.j k] := by
  have hm := valued_meas a U.j i k hi.borel (massNow_read U a d μ).borel
  have hn := valued_meas a U.j i k hi.borel (lastMass_meas U a d μ)
  have h := optional_bounds hs i k hi he
  have h₁ := LiftBound.conditional h.1 zero_le_one hm hn
    (now_nn hs i k I) (end_nn hs i k I) (end_int hs i k hi he)
  have h₂ := LiftBound.conditional h.2 zero_le_one hn hm
    (end_nn hs i k I) (now_nn hs i k I) (now_int hs i k hi he)
  rw [at_stop hs i k hi he] at h₁ h₂
  filter_upwards [h₁,h₂] with o ho hp
  simpa only [one_mul] using le_antisymm (ho.trans_eq (one_mul _)) (hp.trans_eq (one_mul _))

theorem optional_indicator (i k : ℕ) (hi : Early a I)
    (he : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    liftValue a (valued a U.j i k I (massNow U a d μ)) =ᵐ[law a]
      (forget (sample a) ⁻¹' positions a U.j i k I).indicator
        ((law a)[liftValue a (finished U a d μ B K i) | information a U.j k]) := by
  refine (optional_ae hs i k hi he).trans ?_
  rw [restrict_last i k he]
  exact conditional_on_event (finished_int hs i) (positions_known hs.ha hi _ _ _)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.lift_indicator
#print axioms StableHeat.Cut.Ranked.conditional_on_event
#print axioms StableHeat.Cut.Ranked.optional_ae
#print axioms StableHeat.Cut.Ranked.optional_indicator

