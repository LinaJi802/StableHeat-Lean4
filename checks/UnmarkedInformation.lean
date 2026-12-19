import checks.MarkRectangles

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

def skeleton (a : ℝ) (j : ℕ) (v : Outcome) := (unmarked a j v.1,v.2)

lemma skeleton_meas (a j) : Measurable (skeleton a j) :=
  ((unmarked_meas a j).comp measurable_fst).prodMk measurable_snd

/-- All candidate times and locations, the outside noise and *all* coins. -/
@[instance_reducible] def givenSkeleton (a : ℝ) (j : ℕ) :=
  MeasurableSpace.comap (skeleton a j) inferInstance

lemma givenSkeleton_le (a j) : givenSkeleton a j ≤ inferInstanceAs (MeasurableSpace Outcome) :=
  (skeleton_meas a j).comap_le

def allPresent (a : ℝ) (j : ℕ) (I : Finset ℕ) :=
  {v : Outcome | ∀ k ∈ I, occurs a j k v.1}

lemma occurs_known (a j i) :
    MeasurableSet[givenSkeleton a j] {v : Outcome | occurs a j i v.1} := by
  have hm : Measurable (fun z : Unmarked × Coins => (z.1.2 i).1) :=
    ((measurable_pi_apply i).comp measurable_fst.snd).fst
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨_,hm (measurableSet_singleton (1 : ℝ≥0∞)),?_⟩
  ext v
  change flag (occurs a j i v.1) = 1 ↔ occurs a j i v.1
  by_cases h : occurs a j i v.1 <;> simp [h,flag]

lemma allPresent_known (a j I) :
    MeasurableSet[givenSkeleton a j] (allPresent a j I) := by
  simp only [allPresent,ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => occurs_known a j k

theorem rectangle_given (ha : a ∈ Ioo (1:ℝ) 2) {D : ℕ → Set ℝ}
    (hD : ∀ i, MeasurableSet (D i)) {A : Set Outcome}
    (hm : MeasurableSet[givenSkeleton a j] A) (ho : A ⊆ allPresent a j I) :
    sample a ((Prod.fst ⁻¹' markRectangle a j I D) ∩ A) =
      (∏ i ∈ I, uniform (D i)) * sample a A := by
  have h₀ := givenSkeleton_le a j A hm
  have h₁ := (measurable_fst (markRectangle_meas hD a j I)).inter h₀
  have hn : (∏ i ∈ I, uniform (D i)) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ => measure_ne_top uniform (D i)
  rw [sample,Measure.prod_apply_symm h₁,Measure.prod_apply_symm h₀,
    ← lintegral_const_mul' _ _ hn]
  apply lintegral_congr
  intro c
  rw [preimage_inter,← preimage_comp]
  change base a (markRectangle a j I D ∩ (fun ω => (ω,c)) ⁻¹' A) = _
  refine rectangle_law (j := j) (I := I) (A := (fun ω => (ω,c)) ⁻¹' A) ha hD
    ((measurable_id'.prodMk (measurable_const (a := c))) h₀) ?_ ?_
  · intro p q ω h
    obtain ⟨W,_,he⟩ := MeasurableSpace.measurableSet_comap.mp hm
    change (mark a ω p,c) ∈ A ↔ (mark a ω q,c) ∈ A
    rw [← he,mem_preimage,mem_preimage,skeleton,skeleton,h.list_eq ω]
  intro ω hω k hk
  exact ho (show (ω,c) ∈ A from hω) k hk

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.skeleton_meas
#print axioms StableHeat.Selection.Randomized.givenSkeleton_le
#print axioms StableHeat.Selection.Randomized.occurs_known
#print axioms StableHeat.Selection.Randomized.allPresent_known
#print axioms StableHeat.Selection.Randomized.rectangle_given

