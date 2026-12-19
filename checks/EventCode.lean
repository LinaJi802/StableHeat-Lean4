import checks.AnalyticPullback

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
/-! A single Baire-space code for each product-measurable event.
No separability assumption is placed on the initial sample space. -/
open MeasurableSpace
variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]

def CodedEvent (S : Set (I × J)) : Prop :=
  ∃ q : I → Branch, Measurable q ∧ ∃ T : Set (Branch × J), MeasurableSet T ∧
    ∀ w t, (w,t) ∈ S ↔ (q w,t) ∈ T

lemma CodedEvent.box {s : Set I} {t : Set J} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    CodedEvent (s ×ˢ t) := by
  classical
  let q : I → Branch := fun w _ => if w ∈ s then 1 else 0
  have hq : Measurable q := Measurable.of_eval fun _ =>
    Measurable.ite hs measurable_const measurable_const
  have hB : MeasurableSet {v : Branch | v 0 = 1} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  refine ⟨q,hq,_ ×ˢ t,hB.prod ht,fun w y => ?_⟩
  by_cases hw : w ∈ s <;> simp [q,hw]

lemma CodedEvent.union {S : ℕ → Set (I × J)} (hs : ∀ n, CodedEvent (S n)) :
    CodedEvent (⋃ n, S n) := by
  unfold CodedEvent at hs
  choose q hq T hT he using hs
  let p : I → Branch := fun w k => q k.unpair.1 w k.unpair.2
  let u : ℕ → Branch → Branch := fun n x k => x (Nat.pair n k)
  have hp : Measurable p :=
    Measurable.of_eval fun k => (measurable_pi_apply k.unpair.2).comp (hq k.unpair.1)
  have hu (n) : Measurable (u n) :=
    Measurable.of_eval fun k => measurable_pi_apply (Nat.pair n k)
  have hv (n w) : u n (p w) = q n w := by
    funext k
    simp [u,p,Nat.unpair_pair]
  refine ⟨p,hp,⋃ n, (fun z : Branch × J => (u n z.1,z.2)) ⁻¹' T n,
    MeasurableSet.iUnion (fun n =>
      (((hu n).comp measurable_fst).prodMk measurable_snd) (hT n)),fun w t => ?_⟩
  simp only [mem_iUnion,mem_preimage,hv,he]

lemma coded {S : Set (I × J)} (hS : MeasurableSet S) : CodedEvent S := by
  rw [← generateFrom_prod] at hS
  refine generateFrom_induction _ (fun S _ => CodedEvent S) ?_ ?_ ?_ ?_ S hS
  · rintro _ ⟨s,hs,t,ht,rfl⟩ _
    exact CodedEvent.box hs ht
  · exact ⟨fun _ _ => 0,measurable_const,∅,MeasurableSet.empty,fun _ _ => Iff.rfl⟩
  · rintro s _ ⟨q,hq,T,hT,he⟩
    exact ⟨q,hq,Tᶜ,hT.compl,fun w t => not_congr (he w t)⟩
  exact fun _ _ h => CodedEvent.union h

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.CodedEvent.union
#print axioms StableHeat.Growth.Sampling.coded

