import StableHeat.HalfLine.Filtration

/-! The predictable sigma-field in mathlib, including the time-zero generators. -/
noncomputable section
namespace StableHeat.HalfLine
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

def restriction (p : ℝ≥0 × Ω) : ℝ × Ω := ((p.1:ℝ),p.2)

def clip (p : ℝ × Ω) : ℝ≥0 × Ω := (p.1.toNNReal,p.2)

lemma pred_restriction (ℱ : Filtration ℝ m) :
    Measurable[(shorten ℱ).predictable,pred ℱ] (restriction (Ω := Ω)) := by
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨t,A,hA,rfl⟩
  change MeasurableSet[(shorten ℱ).predictable] (restriction ⁻¹' (Ioi t ×ˢ A))
  rcases le_or_gt 0 t with ht|ht
  · let r : ℝ≥0 := ⟨t,ht⟩
    exact measurableSet_predictable_Ioi_prod (𝓕 := shorten ℱ) (i := r) hA
  have hu : MeasurableSet[shorten ℱ ⊥] A := ℱ.mono ht.le _ hA
  have he : restriction ⁻¹' (Ioi t ×ˢ A) =
      {⊥} ×ˢ A ∪ Ioi (⊥ : ℝ≥0) ×ˢ A := by
    ext r
    have h := ht.trans_le r.1.coe_nonneg
    simp only [restriction,mem_preimage,mem_prod,mem_Ioi,mem_union,mem_singleton_iff,h,true_and]
    rcases (bot_le (a := r.1)).eq_or_lt with e|e
    · simp [e.symm]
    · simp only [e,true_and]; tauto
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod hu).union
    (measurableSet_predictable_Ioi_prod hu)

lemma bottom_all (hA : MeasurableSet[𝓖 0] A) :
    MeasurableSet[pred (extendTime 𝓖)] ((univ : Set ℝ) ×ˢ A) := by
  have he : (univ : Set ℝ) ×ˢ A = ⋃ n : ℕ, Ioi (-(n:ℝ)) ×ˢ A := by
    ext p
    simp only [mem_prod,mem_univ,true_and,mem_iUnion,mem_Ioi]
    obtain ⟨n,hn⟩ := exists_nat_gt (-p.1)
    exact ⟨fun h => ⟨n,by linarith,h⟩,fun ⟨_,_,h⟩ => h⟩
  rw [he]
  refine MeasurableSet.iUnion fun n => MeasurableSpace.measurableSet_generateFrom
    ⟨-(n:ℝ),A,?_,rfl⟩
  change MeasurableSet[𝓖 (-(n:ℝ)).toNNReal] A
  rw [Real.toNNReal_eq_zero.mpr (by simp)]
  exact hA

lemma pred_clip (𝓖 : Filtration ℝ≥0 m) :
    Measurable[pred (extendTime 𝓖),𝓖.predictable] (clip (Ω := Ω)) := by
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ (⟨A,hA,rfl⟩|⟨r,A,hA,rfl⟩)
  · have he : clip ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ A) = ((univ : Set ℝ) ×ˢ A) \ (Ioi 0 ×ˢ A) := by
      ext p
      simp only [mem_preimage,clip,mem_prod,mem_singleton_iff,NNReal.bot_eq_zero,
        Real.toNNReal_eq_zero,Set.mem_sdiff,mem_univ,true_and,mem_Ioi,← not_lt]
      tauto
    change MeasurableSet[pred (extendTime 𝓖)] (clip ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ A))
    rw [he]
    refine (bottom_all hA).diff (MeasurableSpace.measurableSet_generateFrom ⟨0,A,?_,rfl⟩)
    change MeasurableSet[𝓖 (0:ℝ).toNNReal] A
    rw [Real.toNNReal_zero]
    exact hA
  · have he : clip ⁻¹' (Ioi r ×ˢ A) = Ioi (r:ℝ) ×ˢ A := by
      ext p
      simp only [mem_preimage,clip,mem_prod,mem_Ioi,Real.lt_toNNReal_iff_coe_lt]
    change MeasurableSet[pred (extendTime 𝓖)] (clip ⁻¹' (Ioi r ×ˢ A))
    rw [he]
    refine MeasurableSpace.measurableSet_generateFrom ⟨(r:ℝ),A,?_,rfl⟩
    change MeasurableSet[𝓖 (r:ℝ).toNNReal] A
    rw [Real.toNNReal_coe]
    exact hA

abbrev SpaceDensity (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ

def PredictableDensity (𝓖 : Filtration ℝ≥0 m) (u : SpaceDensity Ω) : Prop :=
  Measurable[𝓖.predictable.prod inferInstance] (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2)

lemma pred_down {u : Density Ω} (hu : Predictable ℱ u) :
    PredictableDensity (shorten ℱ) (fun t => u (t:ℝ)) :=
  Measurable.comp hu ((pred_restriction ℱ).prodMap (measurable_id' (α := ℝ)))

theorem predictable_iff {v : SpaceDensity Ω} :
    PredictableDensity 𝓖 v ↔ Predictable (extendTime 𝓖) (fun t => v t.toNNReal) := by
  refine ⟨fun hv => Measurable.comp hv ((pred_clip 𝓖).prodMap (measurable_id' (α := ℝ))),?_⟩
  intro hv
  simpa using pred_down hv

end StableHeat.HalfLine

