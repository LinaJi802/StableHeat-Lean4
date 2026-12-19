import checks.OrderAtRanks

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

def valued (a : ℝ) (j i k : ℕ) (I : Outcome → Mark → Mark → Prop)
    (f : Outcome → Mark → Mark → ℝ) :=
  (positions a j i k I).indicator (readPair a j i k f)

lemma valued_meas {f : Outcome → Mark → Mark → ℝ} (a j i k) (hi : BorelEvent I)
    (hf : BorelValue f) : Measurable (valued a j i k I f) :=
  (readPair_meas _ _ _ _ hf).indicator (positions_meas _ _ _ _ hi)

lemma valued_real {f : Outcome → Mark → Mark → ℝ} (a j i k I o) :
    ENNReal.ofReal (valued a j i k I f o) = selectedValue a j i k I (amount f) o := by
  by_cases h : o ∈ positions a j i k I
  · rw [valued,indicator_of_mem h,selectedValue,yes h,one_mul];rfl
  rw [valued,indicator_of_notMem h,selectedValue,no h,zero_mul,ENNReal.ofReal_zero]

lemma valued_nn {f : Outcome → Mark → Mark → ℝ}
    (h : ∀ᵐ o ∂sample a, o ∈ positions a j i k I → 0 ≤ f o (slot a j i o) (slot a j k o)) :
    0 ≤ᵐ[sample a] valued a j i k I f := by
  filter_upwards [h] with o ho
  by_cases he : o ∈ positions a j i k I
  · rw [valued,indicator_of_mem he]
    exact ho he
  rw [valued,indicator_of_notMem he]
  exact le_rfl

def joined (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i k : ℕ) :=
  {o | rankHit U a d μ B K H i o ∧ rankHit U a d μ B K H k o}

lemma joined_meas (a d μ B K H i k) (hj : 1 ≤ U.j) :
    MeasurableSet (joined U a d μ B K H i k) :=
  (mrankHit _ _ _ _ _ _ _ hj).inter (mrankHit _ _ _ _ _ _ _ hj)

def unitEvent (E : Set Outcome) := E.indicator (fun _ => (1:ℝ))

lemma success_real (U a d μ B K H i k I o) :
    ENNReal.ofReal (unitEvent (positions a U.j i k I ∩ joined U a d μ B K H i k) o) =
      selectedValue a U.j i k I (successes U a d μ B K H) o := by
  by_cases he : o ∈ positions a U.j i k I
  · rw [selectedValue,yes he,one_mul,readPair,successes,bothHit]
    have hh := he.2.2.1
    by_cases h : o ∈ joined U a d μ B K H i k
    · rw [yes ⟨hh,h.1.2,h.2.2⟩,unitEvent,indicator_of_mem (mem_inter he h),ENNReal.ofReal_one]
    rw [no (fun e => h ⟨⟨he.1,e.2.1⟩,⟨he.2.1,e.2.2⟩⟩),unitEvent,
      indicator_of_notMem (fun (e : o ∈ positions a U.j i k I ∩ joined U a d μ B K H i k) => h e.2),ENNReal.ofReal_zero]
  rw [selectedValue,no he,zero_mul,unitEvent,indicator_of_notMem (fun (e : o ∈ positions a U.j i k I ∩ joined U a d μ B K H i k) => he e.1),
    ENNReal.ofReal_zero]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.valued_meas
#print axioms StableHeat.Cut.Ranked.valued_real
#print axioms StableHeat.Cut.Ranked.valued_nn
#print axioms StableHeat.Cut.Ranked.joined_meas
#print axioms StableHeat.Cut.Ranked.success_real

