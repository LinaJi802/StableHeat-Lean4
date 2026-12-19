import StableHeat.Loeb.Part

/-! The constant copy preserves countable unions modulo null sets. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]


def diag (A : Set Ω) := ev (fun _ => A)

lemma mdiag {A : Set Ω} (h : MeasurableSet A) : MeasurableSet (diag A) :=
  mev fun _ => h
lemma diag_prob (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} (h : MeasurableSet A) :
    law P (diag A) = P A :=
  tendsto_nhds_unique (event P fun _ => h) tendsto_const_nhds

lemma diag_union {A : ℕ → Set Ω} (h : ∀ i, MeasurableSet (A i)) :
    (⋃ i, diag (A i)) =ᵐ[law P] diag (⋃ i, A i) := by
  have hu : ∀ n, diag (accumulate A n) = accumulate (fun i => diag (A i)) n := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [accumulate_succ,accumulate_succ,← ih]; exact ev_union _ _
  refine ae_eq_of_subset_of_measure_ge ?_ ?_
    (MeasurableSet.iUnion (fun i => mdiag (h i))).nullMeasurableSet (measure_ne_top _ _)
  · refine iUnion_subset fun i w hw => ?_
    exact Eventually.mono hw fun _ hh => mem_iUnion.mpr ⟨i,hh⟩
  rw [diag_prob P (MeasurableSet.iUnion h),measure_iUnion_eq_iSup_accumulate,
    measure_iUnion_eq_iSup_accumulate]
  refine le_of_eq (iSup_congr fun i => ?_)
  rw [← hu,diag_prob P]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => h j

lemma diag_level {g : Ω → ℝ} {f : Sample Ω → ℝ} (hm : Measurable g)
    (ht : Tracks P (fun _ => g) f) (c : ℝ) :
    {w | c < f w} =ᵐ[law P] diag {ω | c < g ω} := by
  let A := fun k : ℕ => {ω | c + (weightAt k : ℝ) < g ω}
  have hA : ∀ k, MeasurableSet (A k) := fun _ => measurableSet_lt measurable_const hm
  have hh {x : ℝ} (h : c < x) : ∃ k, c + (weightAt k : ℝ) < x := by
    have hu := (NNReal.tendsto_coe.mpr weightAt_zero).const_add c
    simp only [NNReal.coe_zero,add_zero] at hu
    exact (hu.eventually (gt_mem_nhds h)).exists
  have hl (k) : c < c + (weightAt k : ℝ) := lt_add_of_pos_right _ (weightAt_pos k)
  have he : (⋃ k, A k) = {ω | c < g ω} := by
    ext ω
    exact mem_iUnion.trans ⟨fun ⟨k,h⟩ => (hl k).trans h,hh⟩
  rw [← he]
  have hu := diag_union (P := P) hA
  suffices he' : {w | c < f w} =ᵐ[law P] (⋃ i, diag (A i)) from he'.trans hu
  filter_upwards [ht] with w hw
  constructor
  · intro h
    obtain ⟨k,hk⟩ := hh h
    exact mem_iUnion.mpr ⟨k,hw.eventually (lt_mem_nhds hk)⟩
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact (hl k).trans_le (ge_of_tendsto hw (Eventually.mono hk fun _ hg => le_of_lt hg))

@[instance_reducible] def compatible (P : Measure Ω) [IsProbabilityMeasure P] (p : Sample Ω → Ω) :
    MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet A ∧ p ⁻¹' A =ᵐ[law P] diag A
  measurableSet_empty := ⟨MeasurableSet.empty,by simp [diag]⟩
  measurableSet_compl A h := by
    refine ⟨h.1.compl,?_⟩
    rw [preimage_compl,diag,ev_compl]
    exact ae_eq_set_compl.mpr (by rw [compl_compl]; exact h.2)
  measurableSet_iUnion A h := by
    refine ⟨MeasurableSet.iUnion fun n => (h n).1,?_⟩
    rw [preimage_iUnion]
    have hu := diag_union (P := P) (A := A) fun n => (h n).1
    suffices hh : (⋃ i, p ⁻¹' A i) =ᵐ[law P] (⋃ i, diag (A i)) from hh.trans hu
    filter_upwards [ae_all_iff.mpr (fun i => (h i).2)] with w hw
    exact mem_iUnion.trans ((exists_congr hw).trans mem_iUnion.symm)

lemma compatible_test {g : Ω → ℝ} {p : Sample Ω → Ω} (hm : Measurable g)
    (ht : Tracks P (fun _ => g) (g ∘ p)) : Measurable[compatible P p] g :=
  measurable_of_Ioi fun c => ⟨hm measurableSet_Ioi,diag_level hm ht c⟩

end StableHeat.Loeb
