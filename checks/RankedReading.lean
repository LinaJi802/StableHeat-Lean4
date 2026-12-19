import checks.BothInShell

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

def readPair {V : Type*} (a : ℝ) (j i k : ℕ) (F : Outcome → Mark → Mark → V) (o : Outcome) :=
  F o (slot a j i o) (slot a j k o)

def BorelValue {V : Type*} [MeasurableSpace V] (F : Outcome → Mark → Mark → V) :=
  Measurable (fun z : Outcome × Mark × Mark => F z.1 z.2.1 z.2.2)

lemma BorelValue.read {V : Type*} [MeasurableSpace V] {F : Outcome → Mark → Mark → V}
    {R : Λ → Outcome} (h : BorelValue F) (ho : Measurable R)
    (hp : Measurable P) (hq : Measurable Q) :
    Measurable (fun z => F (R z) (P z) (Q z)) :=
  Measurable.comp h (ho.prodMk (hp.prodMk hq))

lemma readPair_meas {V : Type*} [MeasurableSpace V] {F : Outcome → Mark → Mark → V}
    (a j i k) (hf : BorelValue F) :
    Measurable (readPair a j i k F) :=
  hf.read measurable_id' (slot_meas ..) (slot_meas ..)

structure EarlyValue (a : ℝ) {V : Type*} [MeasurableSpace V]
    (F : Outcome → Mark → Mark → V) : Prop where
  borel : BorelValue F
  fixed : ∀ o p q r, p.1 < q.1 → q.1 < r.1 → F (insertPoint a o r) p q = F o p q

lemma read_held {V : Type*} [MeasurableSpace V] [Zero V] {F : Outcome → Mark → Mark → V}
    (ha : a ∈ Ioo (1:ℝ) 2) (hi : Early a I) (hf : EarlyValue a F) (j i k) :
    Measurable[information a j k] (fun o => (positions a j i k I).indicator
      (readPair a j i k F) (forget (sample a) o)) := by
  intro S hS
  have h₁ : Early a (fun o p q => I o p q ∧ F o p q ∈ S) := by
    refine ⟨MeasurableSet.inter hi.borel (hf.borel hS),?_⟩
    intro o p q r hp hq
    rw [hi.fixed o p q r hp hq,hf.fixed o p q r hp hq]
  have hm := positions_known ha h₁ j i k
  by_cases hz : (0:V) ∈ S
  · refine ((positions_known ha hi j i k).compl.union hm).congr ?_
    ext o
    by_cases h : forget (sample a) o ∈ positions a j i k I
    · rw [mem_preimage,indicator_of_mem h,mem_union,mem_compl_iff,mem_preimage,or_iff_right (not_not.mpr h)]
      exact ⟨fun he => he.2.2.2.2,fun he => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,he⟩⟩
    rw [mem_preimage,indicator_of_notMem h]
    exact iff_of_true (Or.inl h) hz
  refine hm.congr ?_
  ext o
  by_cases h : forget (sample a) o ∈ positions a j i k I
  · rw [mem_preimage,mem_preimage,indicator_of_mem h]
    exact ⟨fun he => he.2.2.2.2,fun he => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,he⟩⟩
  rw [mem_preimage,mem_preimage,indicator_of_notMem h]
  exact iff_of_false (fun he => h ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1⟩) hz

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.readPair_meas
#print axioms StableHeat.Cut.Ranked.read_held

