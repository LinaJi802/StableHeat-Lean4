import StableHeat.Approx.Bound

/-! Predictability, support, and the finite set of possible sections of a schedule. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}


open Function
namespace Plan

lemma known (h : Plan a ℱ t s F) : Known ℱ F := by
  let _ := predict ℱ
  induction h with
  | zero => exact measurable_const
  | @branch s F G B _ hB hf hg ih ik =>
    classical
    have he : MeasurableSet {q : Ω × Mark | s < q.2.1 ∧ q.1 ∈ B} :=
      MeasurableSpace.measurableSet_generateFrom (time_gate hB)
    change Measurable (uncurry _)
    convert Measurable.ite he (show Measurable (uncurry F) from ih)
      (show Measurable (uncurry G) from ik) using 1
    ext q
    by_cases hs : s < q.2.1
    · by_cases hw : q.1 ∈ B <;> simp [uncurry,hs,hw]
    by_cases hw : q.1 ∈ B <;> simp [uncurry,hs,hw,hf.early _ _ (not_lt.mp hs),
      hg.early _ _ (not_lt.mp hs)]
    exact Classical.decPred _
  | cons _ _ _ hf _ ih => exact (hf.meas.comp (predict_mark ℱ)).add ih

lemma time (h : Plan a ℱ t s F) (ω p) (hp : p.1 ∉ Ioc s t) : F ω p = 0 := by
  induction h with
  | zero => rfl
  | branch B _ _ _ ih ik =>
    by_cases he : ω ∈ B <;> simp [he,ih hp,ik hp]
  | cons _ hr ht hf _ ih =>
    simp only [hf.time p (fun h => hp ⟨h.1,h.2.trans ht⟩),
      ih (fun h => hp ⟨hr.trans_lt h.1,h.2⟩),zero_add]

lemma finite (h : Plan a ℱ t s F) :
    ∃ D : Set (Mark → ℝ), D.Finite ∧ (∀ f ∈ D, Measurable f ∧ Integrable f (intensity a)) ∧
      ∀ ω, F ω ∈ D := by
  induction h with
  | zero => exact ⟨{0},finite_singleton _,by
      rintro f (rfl : f = 0); exact ⟨measurable_const,integrable_zero _ _ _⟩,fun _ => rfl⟩
  | @branch s F G B _ hB hf hg ih ik =>
    obtain ⟨D,hD,hd,he⟩ := ih
    obtain ⟨E,hE,hk,hl⟩ := ik
    refine ⟨_,hD.union hE,fun f hf => hf.elim (hd f) (hk f),fun w => ?_⟩
    by_cases h : w ∈ B
    · rw [piecewise_eq_of_mem _ _ _ h]; exact Or.inl (he w)
    · rw [piecewise_eq_of_notMem _ _ _ h]; exact Or.inr (hl w)
  | @cons s r F _ _ _ f hf _ ih =>
    obtain ⟨D,hD,hd,he⟩ := ih
    refine ⟨_,hD.image (fun g => f+g),?_,fun w => ⟨_,he w,rfl⟩⟩
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨hf.meas.add (hd _ hg).1,hf.integrable.add (hd _ hg).2⟩

end Plan
end StableHeat.Poisson

