import StableHeat.Loeb.Conditional

/-! First-hit estimates on arbitrary countable time sets by splitting the earliest time on finite grids. -/
noncomputable section
namespace StableHeat.Cross
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {D : Set ℝ} {E C : ℝ → Set Ω} {A : Set Ω} {s t u v a b : ℝ}
  {g : Ω → ℝ} {Y : ℝ → Ω → ℝ}


def hit (D : Set ℝ) (E C : ℝ → Set Ω) (s : ℝ) :=
  {w | ∃ t ∈ D, s ≤ t ∧ w ∈ E t ∧ w ∈ C t}

omit m in
lemma anti (D E C) : Antitone (hit (Ω := Ω) D E C) := by
  rintro s t h w ⟨r,hr,ht,he,hc⟩
  exact ⟨r,hr,h.trans ht,he,hc⟩

lemma mhit (hd : D.Countable) (he : ∀ t ∈ D, MeasurableSet (E t))
    (hc : ∀ t, MeasurableSet (C t)) (s) : MeasurableSet (hit D E C s) := by
  have hh : hit D E C s = ⋃ t ∈ D ∩ Ici s, E t ∩ C t := by
    ext w; simp [hit]; grind
  rw [hh]
  exact MeasurableSet.biUnion (hd.mono inter_subset_left) fun t ht => (he t ht.1).inter (hc _)

private lemma fin_hit (hm : ∀ t ∈ D, MeasurableSet[ℱ t] (E t)) (hc : Antitone C)
    (hi : Integrable g P) (hn : ∀ w, 0 ≤ g w)
    (he : ∀ t ∈ D, ∀ A, MeasurableSet[ℱ t] A → A ⊆ E t →
      P.real (A ∩ C t) ≤ ∫ w in A, g w ∂P)
    (F : Finset ℝ) (hd : ∀ t ∈ F, t ∈ D)
    (hA : ∀ t ∈ F, MeasurableSet[ℱ t] A) :
    P.real {w | w ∈ A ∧ ∃ t ∈ F, w ∈ E t ∧ w ∈ C t} ≤ ∫ w in A, g w ∂P := by
  classical
  induction F using Finset.induction_on_min generalizing A with
  | empty =>
    simp only [Finset.notMem_empty,false_and,exists_false,and_false,ofPred_false,measureReal_empty]
    exact integral_nonneg hn
  | insert s F hs ih =>
    have sd := hd s (Finset.mem_insert_self _ _)
    have sa := hA s (Finset.mem_insert_self _ _)
    have se := hm s sd
    have hu := he s sd _ (sa.inter se) inter_subset_right
    have hv := ih (fun t h => hd t (Finset.mem_insert_of_mem h)) (A := A ∩ (E s)ᶜ)
      (fun t h => ℱ.mono (hs t h).le _ (sa.inter se.compl))
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      ((add_le_add hu hv).trans_eq ?_))
    · rintro w ⟨hw,t,ht,ht',hc'⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact Or.inl ⟨⟨hw,ht'⟩,hc'⟩
      by_cases h : w ∈ E s
      · exact Or.inl ⟨⟨hw,h⟩,hc (hs _ ht).le hc'⟩
      exact Or.inr ⟨⟨hw,h⟩,t,ht,ht',hc'⟩
    · rw [← setIntegral_union _ (ℱ.le s _ (sa.inter se.compl)) hi.integrableOn hi.integrableOn,
        inter_union_compl]
      exact disjoint_left.mpr fun _ hw hh => hh.2 hw.2

theorem hit_bound (hd : D.Countable) (hm : ∀ t ∈ D, MeasurableSet[ℱ t] (E t)) (hc : Antitone C)
    (hi : Integrable g P) (hn : ∀ w, 0 ≤ g w)
    (he : ∀ t ∈ D, ∀ A, MeasurableSet[ℱ t] A → A ⊆ E t →
      P.real (A ∩ C t) ≤ ∫ w in A, g w ∂P)
    (hA : MeasurableSet[ℱ s] A) :
    P.real (A ∩ hit D E C s) ≤ ∫ w in A, g w ∂P := by
  classical
  rcases (D ∩ Ici s).eq_empty_or_nonempty with h|h
  · have hx : hit D E C s = ∅ := subset_empty_iff.mp (by
      rintro w ⟨t,ht,hs,_⟩; exact h.subset ⟨ht,hs⟩)
    rw [hx,inter_empty,measureReal_empty]; exact integral_nonneg hn
  obtain ⟨f,hf⟩ := (hd.mono (inter_subset_left (t := Ici s))).exists_eq_range h
  let F := fun n => (Finset.range n).image f
  let B := fun n => {w | w ∈ A ∧ ∃ t ∈ F n, w ∈ E t ∧ w ∈ C t}
  have hx (n) (t) (ht : t ∈ F n) : t ∈ D ∩ Ici s := by
    rw [hf]; obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht; exact ⟨i,hi⟩
  have hu : Monotone B := by
    rintro n k h w ⟨hw,t,ht,h'⟩
    exact ⟨hw,t,Finset.image_mono f (Finset.range_mono h) ht,h'⟩
  have hb : (⋃ n, B n) = A ∩ hit D E C s := by
    ext w
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hw,t,ht,he,hc⟩
      exact ⟨hw,t,(hx n t ht).1,(hx n t ht).2,he,hc⟩
    · rintro ⟨hw,t,ht,hs,he,hc⟩
      obtain ⟨i,rfl⟩ := hf.subset (show t ∈ D ∩ Ici s from ⟨ht,hs⟩)
      exact ⟨i+1,hw,_,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,he,hc⟩
  rw [← hb]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) hu)) fun n => ?_
  exact fin_hit hm hc hi hn he (F n) (fun t ht => (hx n t ht).1)
    (fun t ht => ℱ.mono (hx n t ht).2 _ hA)

end StableHeat.Cross
