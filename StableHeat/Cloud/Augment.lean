import StableHeat.Cloud.Slab

/-! Completion of the underlying probability space and of all the
past σ-fields. A representative of a right-limit event can be chosen
in the uncompleted right limit by taking a countable liminf. -/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Topology MeasurableSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (ℱ : Filtration ℝ m)

abbrev Aug := NullMeasurableSpace Ω P
def forget (ω : Aug P) : Ω := ω

lemma mforget : Measurable (forget P) := fun _ h => h.nullMeasurableSet

lemma completion_preserves : MeasurePreserving (forget P) P.completion P := by
  refine ⟨mforget P,?_⟩
  ext A h
  rw [Measure.map_apply (mforget P) h]
  rfl

lemma completion_integral {f : Ω → ℝ} {A : Set Ω} (hf : Measurable f) (ha : MeasurableSet A) :
    (∫ ω in (forget P) ⁻¹' A, f (forget P ω) ∂P.completion) = ∫ ω in A, f ω ∂P := by
  conv_rhs => rw [← (completion_preserves P).map_eq]
  exact (setIntegral_map ha hf.aestronglyMeasurable (mforget P).aemeasurable).symm

def augment : Filtration ℝ (inferInstance : MeasurableSpace (Aug P)) where
  seq t := eventuallyMeasurableSpace (ℱ t) (ae P)
  mono' _ _ h _ := fun ⟨A,hA,he⟩ => ⟨A,ℱ.mono h _ hA,he⟩
  le' t _ := fun ⟨A,hA,he⟩ => ⟨A,ℱ.le t _ hA,he⟩

instance augment_complete : (augment P ℱ).IsComplete P.completion where
  measurableSet_of_null := by
    intro A hA t
    refine ⟨(∅ : Set Ω),@MeasurableSet.empty Ω (ℱ t),?_⟩
    exact ae_eq_empty.mpr hA

lemma augment_adapted (t) : Measurable[augment P ℱ t,ℱ t] (forget P) :=
  fun _ h => ⟨_,h,.rfl⟩

lemma augment_event {t : ℝ} {A : Set (Aug P)} (hA : MeasurableSet[augment P ℱ t] A) :
    ∃ B : Set Ω, MeasurableSet[ℱ t] B ∧ A =ᵐ[P.completion] (forget P) ⁻¹' B := hA

lemma down_times (t : ℝ) :
    ∃ u : ℕ → ℝ, (∀ n, t < u n) ∧ Tendsto u atTop (𝓝 t) := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto t
  exact ⟨u,hu,ht⟩

lemma augment_right :
    (augment P ℱ).rightCont ≤ augment P ℱ.rightCont := by
  intro t A hA
  rw [Filtration.rightCont_eq] at hA
  obtain ⟨u,hu,ht⟩ := down_times t
  have he (n : ℕ) : ∃ B : Set Ω, MeasurableSet[ℱ (u n)] B ∧ A =ᵐ[P.completion] (forget P) ⁻¹' B :=
    augment_event P ℱ (measurableSet_iInf.mp (measurableSet_iInf.mp hA (u n)) (hu n))
  choose B hm hb using he
  refine ⟨liminf B atTop,?_,?_⟩
  · rw [Filtration.rightCont_eq]
    refine measurableSet_iInf.mpr fun s => measurableSet_iInf.mpr fun h => ?_
    have hv := ht.eventually (gt_mem_nhds h)
    have hf : B =ᶠ[atTop] (fun n => if u n < s then B n else ∅) :=
      hv.mono fun _ h => (ite_eq_left h).symm
    change @MeasurableSet Ω (ℱ s) (liminf B atTop)
    rw [liminf_congr hf]
    let := ℱ s
    refine MeasurableSet.measurableSet_liminf fun n => ?_
    split_ifs with h'
    · exact ℱ.mono h'.le _ (hm n)
    · exact MeasurableSet.empty
  · have he : ∀ᵐ ω ∂P, ∀ n, ω ∈ A ↔ forget P ω ∈ B n := ae_all_iff.mpr fun n => hb n
    filter_upwards [he] with ω hw
    change ω ∈ A ↔ forget P ω ∈ liminf B atTop
    rw [mem_liminf_iff_eventually_mem]
    exact ⟨fun h => Eventually.of_forall fun n => (hw n).mp h,
      fun h => h.exists.elim fun n hn => (hw n).mpr hn⟩

instance augment_usual [ℱ.IsRightContinuous] : (augment P ℱ).IsRightContinuous := by
  have hu := augment_right P ℱ
  rw [Filtration.IsRightContinuous.eq (𝓕 := ℱ)] at hu
  exact ⟨hu⟩

end StableHeat.Poisson
