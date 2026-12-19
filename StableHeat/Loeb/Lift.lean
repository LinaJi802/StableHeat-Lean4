import StableHeat.Loeb.Pointwise

/-! Every measurable event of the enlarged past has an internal representative modulo null sets. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} {r : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit m in
lemma finite_cover {D : ℕ → Set (Sample Ω)} (h : ∀ i, D i ∈ ringSets r) (k : ℕ) :
    ∃ V ∈ ringSets r, V ⊆ ⋃ i, D i ∧ ∀ i ≤ k, D i ⊆ V := by
  induction k with
  | zero => exact ⟨D 0,h 0,subset_iUnion _ _,by simp⟩
  | succ k ih =>
    obtain ⟨V,hV,h₁,h₂⟩ := ih
    refine ⟨_,(ring_sets r).union_mem hV (h (k+1)),union_subset h₁ (subset_iUnion _ _),
      fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl|hh
    · exact subset_union_right
    exact (h₂ i (Nat.le_of_lt_succ hh)).trans subset_union_left

lemma internal_union (P : Measure Ω) [IsProbabilityMeasure P] (hr : r ≤ m)
    {A : ℕ → ℕ → Set Ω} (h : ∀ i n, MeasurableSet[r] (A i n)) :
    ∃ B : ℕ → Set Ω, (∀ n, MeasurableSet[r] (B n)) ∧ (⋃ i, ev (A i)) =ᵐ[law P] ev B := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let D := ⋃ i, ev (A i)
  let c := (law P).real D
  let E := {S : Set Ω // MeasurableSet[r] S}
  have : Nonempty E := ⟨⟨∅,@MeasurableSet.empty Ω r⟩⟩
  let R := fun i n => {V : E | A i n ⊆ V.val ∧ P.real V.val ≤ c+1/(i+1:ℝ)}
  have he (k) : ∃ x : Sample E, ∀ i ≤ k, x ∈ ev (R i) := by
    obtain ⟨_,⟨B,hB,rfl⟩,hb,he⟩ := finite_cover (r := r) (D := fun i => ev (A i))
      (fun i => ⟨A i,h i,rfl⟩) k
    refine ⟨⟨fun n => ⟨B n,hB n⟩⟩,fun i hi => ?_⟩
    have hk : (law P).real (ev B) < c+1/(i+1:ℝ) :=
      (show (law P).real (ev B) ≤ c from measureReal_mono hb).trans_lt
        (lt_add_of_pos_right _ (by positivity))
    exact (ev_subset.mp (he i hi)).and ((event_real P (fun n => hr _ (hB n))).eventually
      (ge_mem_nhds hk))
  choose x hx using he
  obtain ⟨z,hz⟩ := diagonal R x hx
  let B := fun n => (z.get n).val
  have hB : ∀ n, MeasurableSet[r] (B n) := fun n => (z.get n).property
  have hs : D ⊆ ev B := iUnion_subset fun i => ev_subset.mpr
    (Eventually.mono (hz i) fun _ hh => hh.1)
  have hm : MeasurableSet D := MeasurableSet.iUnion fun i => mev fun n => hr _ (h i n)
  refine ⟨B,hB,ae_eq_of_subset_of_measure_ge hs ?_ hm.nullMeasurableSet (measure_ne_top _ _)⟩
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  change (law P).real (ev B) ≤ c
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_add c
  rw [add_zero] at ht
  exact ge_of_tendsto' ht fun i => le_of_tendsto (event_real P (fun n => hr _ (hB n)))
    (Eventually.mono (hz i) fun _ hh => hh.2)

theorem lift_event (P : Measure Ω) [IsProbabilityMeasure P] (hr : r ≤ m)
    {D : Set (Sample Ω)} (hd : MeasurableSet[sigma r] D) :
    ∃ B : ℕ → Set Ω, (∀ n, MeasurableSet[r] (B n)) ∧ D =ᵐ[law P] ev B := by
  have hp : IsPiSystem (ringSets r) := fun _ h _ k _ => (ring_sets r).inter_mem h k
  induction D,hd using MeasurableSpace.induction_on_inter (show sigma r = _ from rfl) hp with
  | empty => exact ⟨_,fun _ => @MeasurableSet.empty Ω r,by rw [ev_empty]⟩
  | basic D hd => obtain ⟨A,hA,rfl⟩ := hd; exact ⟨_,hA,.rfl⟩
  | compl D hd ih =>
    obtain ⟨A,hA,h⟩ := ih
    exact ⟨_,fun n => (hA n).compl,by rw [ev_compl,ae_eq_set_compl,compl_compl]; exact h⟩
  | iUnion D hd hm ih =>
    choose A hA he using ih
    obtain ⟨B,hB,hb⟩ := internal_union P hr hA
    have hu : (⋃ i, D i) =ᵐ[law P] ⋃ i, ev (A i) := by
      filter_upwards [ae_all_iff.mpr he] with w hw
      simp only [mem_iUnion]
      exact exists_congr hw
    exact ⟨B,hB,hu.trans hb⟩

end StableHeat.Loeb

