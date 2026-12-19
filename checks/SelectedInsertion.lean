import checks.DoublePick

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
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

lemma selected_meas (a j i k) (hi : BorelEvent I) (hf : BorelValue F) :
    Measurable (selectedValue a j i k I F) :=
  (mflag (I := fun o => o ∈ positions a j i k I) (positions_meas a j i k hi)).mul
    (readPair_meas _ _ _ _ hf)

def atCoins (F : Outcome → Mark → Mark → ℝ≥0∞) (c : Coins) (w : World) :=
  F (w,c)

theorem selected_insertion (ha : a ∈ Ioo (1:ℝ) 2) (j i k)
    (hA : MeasurableSet A) (hi : BorelEvent I) (hf : BorelValue F) :
    (∫⁻ o in A, selectedValue a j i k I F o ∂sample a) =
      ∫⁻ c, ∫⁻ p, ∫⁻ q, twice a p q (insertEvent a j i k A I c p q) (atCoins F c)
        ∂intensity a ∂intensity a ∂coins := by
  have hm : Measurable (fun o => flag (o ∈ A) * selectedValue a j i k I F o) :=
    (mflag (I := fun o => o ∈ A) hA).mul (selected_meas a j i k hi hf)
  have he := flag_set (sample a) (I := fun o => o ∈ A) hA (selectedValue a j i k I F)
  simp only [ofPred_mem_eq] at he
  rw [← he,Randomized.sample,
    lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_congr fun c => ?_
  refine Eq.trans ?_ ((pairs_eq a (entry_meas a j i k c hA hi hf) (entry_zero a j i k A I F c)).trans ?_)
  case refine_2 =>
    refine lintegral_congr fun p => lintegral_congr fun q => lintegral_congr fun w => ?_
    simp only [entry,insertEvent,mem_ofPred_eq,atCoins]
  refine lintegral_congr_ae ?_
  filter_upwards [candidates ha j] with w hw
  obtain ⟨S,hS⟩ := hw
  exact (entry_count hS i k A I F c).symm

lemma inserted_empty (hn : ¬(eligible a j p ∧ eligible a j q ∧ p.1 < q.1)) (i k A I c) :
    insertEvent a j i k A I c p q = ∅ := by
  apply eq_empty_of_forall_notMem
  intro w h
  exact hn ⟨h.2.1.1,h.2.2.1.1,h.2.2.2.1⟩

lemma empty_twice (a p q F) : twice a p q ∅ F = 0 := by
  simp [twice,flag]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.selected_meas
#print axioms StableHeat.Cut.Ranked.selected_insertion
#print axioms StableHeat.Cut.Ranked.inserted_empty
#print axioms StableHeat.Cut.Ranked.empty_twice

