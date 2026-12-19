import checks.SingleRankCharges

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

def present (a : ℝ) (j i : ℕ) (V : Outcome → Mark → Prop) :=
  {o : Outcome | occurs a j i o.1 ∧ V o (slot a j i o)}

lemma present_known (ha : a ∈ Ioo (1:ℝ) 2) (j i) {V : Outcome → Mark → Prop}
    (hm : MeasurableSet {z : Outcome × Mark | V z.1 z.2})
    (hv : ∀ o p r, p.1 < r.1 → (V (insertPoint a o r) p ↔ V o p)) :
    MeasurableSet[information a j i] (forget (sample a) ⁻¹' present a j i V) := by
  apply read_at_stop
  intro t
  let B := {o : Outcome | o.1 ∈ seen a j i t ∧ (pickBy a j i t o.1).1 ≤ t ∧
    V o (pickBy a j i t o.1)}
  refine ⟨B,?_,?_⟩
  · have hh := (pickBy_meas a j i t).comp (show Measurable (Prod.fst : Outcome → World) from measurable_fst)
    have hs : MeasurableSet (seen a j i t) := (flow a).le _ _ (seen_read a j i t)
    refine read_event ((hs.preimage measurable_fst).inter
      ((measurableSet_le hh.fst measurable_const).inter
        (hm.preimage (measurable_id'.prodMk hh)))) ?_
    intro c w r hr
    simp only [B,mem_ofPred_eq,seen_mark a j _ w hr,pickBy_mark a j _ w hr]
    exact and_congr_right fun _ => and_congr_right fun ht => hv (w,c) _ r (ht.trans_lt hr)
  filter_upwards [good_list ha j] with o ho
  obtain ⟨S,h⟩ := ho
  constructor
  · rintro ⟨⟨hi,he⟩,ht⟩
    have hx : (pick a j i o.1).1 ≤ t :=
      WithTop.coe_le_coe.mp ((exact_stop h hi o.2).symm.trans_le ht)
    have hy := (seen_iff h i t).mpr ⟨hi,hx⟩
    refine ⟨hy,?_⟩
    rw [pickBy_eq h hy]
    exact ⟨hx,he⟩
  rintro ⟨hi,he⟩
  obtain ⟨hi',ht⟩ := (seen_iff h i t).mp hi
  rw [pickBy_eq h hi] at he
  exact ⟨⟨hi',he.2⟩,(exact_stop h hi' o.2).trans_le (WithTop.coe_le_coe.mpr ht)⟩

lemma accepted_known (ha : a ∈ Ioo (1:ℝ) 2) (U d μ B K i) :
    MeasurableSet[information a U.j i] (forget (sample a) ⁻¹' singleAccepted U a d μ B K i) :=
  present_known ha U.j i (V := fun o p => accepted U a d μ B K o.1 o.2 p)
    (maccepted _ _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd)
    (fun _ _ _ h => accepted_before _ _ _ _ _ _ _ _ h.le)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.present_known
#print axioms StableHeat.Cut.Ranked.accepted_known

