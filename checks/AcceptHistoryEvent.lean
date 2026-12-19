import checks.DecisionHistory

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

variable {S : Finset Mark}
open Cut (States net)

variable {E : Set Snapshot}

def information (U : Rule) (a d : ℝ) (μ : State) (i : ℕ) (o : Outcome) :=
  takeSnapshot U a d μ i o.1 o.2 (pick a U.j i o.1)

lemma information_meas (U a d μ i) : Measurable (information U a d μ i) :=
  takeSnapshot_meas _ _ _ _ _ measurable_fst measurable_snd ((mpick ..).comp measurable_fst)

def recordedAcceptance (U : Rule) (a d : ℝ) (μ : State) (C K : ℝ) (i : ℕ)
    (E : Set Snapshot) (ω : World) (u : Coins) (p : Mark) :=
  atRank a U.j i ω p ∧ accepted U a d μ C K ω (prefixCoins i u) p ∧
    takeSnapshot U a d μ i ω u p ∈ E

lemma recorded_seen (U a d μ C K i) (hE : MeasurableSet E) :
    Seen U a d μ (recordedAcceptance U a d μ C K i E) := by
  refine ⟨(matRank a U.j i measurable_fst.fst measurable_snd).inter
    ((maccepted _ _ _ _ _ _ measurable_fst.fst
      ((prefixCoins_meas _).comp measurable_fst.snd) measurable_snd).inter
        ((takeSnapshot_meas _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd) hE)),
    ?_,fun ω u p q ht => ?_,fun ω u p => ?_⟩
  · intro ω u p hx
    have h := accepted_offer hx.2.1
    simpa only [offer,hx.1.2,prefixCoins,le_refl,ite_true] using h
  · rw [recordedAcceptance,recordedAcceptance,atRank,atRank,
      index_insert _ _ _ ht.le,accepted_before _ _ _ _ _ _ _ _ ht.le]
    exact and_congr Iff.rfl (and_congr Iff.rfl ((takeSnapshot_past U a d μ i u p hE).2 ω q ht))
  unfold recordedAcceptance
  refine and_congr_right fun hi => ?_
  simp only [hi.2,takeSnapshot,prefix_again]

lemma recorded_integral (hc : Candidates a U.j ω S) (d μ C K i E u)
    (g : Mark → ℝ≥0∞) :
    (∫⁻ p, flag (recordedAcceptance U a d μ C K i E ω u p)*g p ∂N ω) =
    flag ((ω,u) ∈ acceptedIndex U a d μ C K i ∧ information U a d μ i (ω,u) ∈ E) *
      g (pick a U.j i ω) := by
  let f := fun p => flag (accepted U a d μ C K ω (prefixCoins i u) p ∧
    takeSnapshot U a d μ i ω u p ∈ E) * g p
  have hf : (∫⁻ p, flag (recordedAcceptance U a d μ C K i E ω u p)*g p ∂N ω) =
      collect a U.j i ω f := by
    refine lintegral_congr fun p => ?_
    rw [recordedAcceptance,flag_and,mul_assoc]
  rw [hf,hc.collect_pick]
  unfold f
  rw [← mul_assoc,← flag_and]
  refine congrArg (· * g _) (flag_eq ?_)
  change (occurs a U.j i ω ∧ _) ↔ (occurs a U.j i ω ∧ _) ∧ _
  rw [and_assoc]
  refine and_congr_right fun ho => ?_
  obtain ⟨p,hp,hi⟩ := (hc.occurs_iff i).mp ho
  unfold information
  dsimp only
  rw [hc.pick_eq hp hi,hc.accepted_prefix d μ C K u hi]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.information_meas
#print axioms StableHeat.Selection.Randomized.recorded_seen
#print axioms StableHeat.Selection.Randomized.recorded_integral

