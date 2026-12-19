import StableHeat.Loeb.Bounded

/-! Measurability and almost sure finiteness of the real standard part. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {X Y : ℕ → Ω → ℝ} {x y : Sample Ω → ℝ} {C ε : ℝ}


open scoped Classical

def boundedAt (X : ℕ → Ω → ℝ) : Set (Sample Ω) :=
  ⋃ k : ℕ, ev (fun n => {ω | |X n ω| ≤ (k : ℝ)})

def st (X : ℕ → Ω → ℝ) (w : Sample Ω) :=
  if w ∈ boundedAt X then L.limUnder (fun n => X n (w.get n)) else 0

lemma mboundedAt (hm : ∀ n, Measurable (X n)) : MeasurableSet (boundedAt X) :=
  MeasurableSet.iUnion fun _ => mev fun n => measurableSet_le (continuous_abs.measurable.comp (hm n)) measurable_const

omit m in
lemma st_limit {w : Sample Ω} (hw : w ∈ boundedAt X) :
    Tendsto (fun n => X n (w.get n)) L (𝓝 (st X w)) := by
  rw [st,ite_eq_left hw]
  obtain ⟨k,hk⟩ := mem_iUnion.mp hw
  obtain ⟨r,_,hr⟩ := compact_limit (f := fun n => X n (w.get n))
    (isCompact_Icc (a := -(k:ℝ)) (b := (k:ℝ))) (Eventually.mono hk fun _ h => abs_le.mp h)
  rw [hr.limUnder_eq]
  exact hr

omit m in
lemma st_eq {w : Sample Ω} {r : ℝ} (hw : Tendsto (fun n => X n (w.get n)) L (𝓝 r)) :
    st X w = r := by
  obtain ⟨k,hk⟩ := exists_nat_gt |r|
  exact tendsto_nhds_unique (st_limit (mem_iUnion.mpr
    ⟨k,hw.abs.eventually (ge_mem_nhds hk)⟩ : w ∈ boundedAt X)) hw

lemma mst (hm : ∀ n, Measurable (X n)) : Measurable (st X) := by
  apply measurable_of_Ioi
  intro r
  let D := ⋃ q : ℚ, ⋃ (_ : r < (q : ℝ)), ev (fun n => {ω | (q : ℝ) < X n ω})
  have hd : MeasurableSet D := MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    mev fun n => measurableSet_lt measurable_const (hm n)
  have he : st X ⁻¹' Ioi r = (boundedAt X ∩ D) ∪ ((boundedAt X)ᶜ ∩ {w | r < (0:ℝ)}) := by
    ext w
    by_cases hw : w ∈ boundedAt X
    · simp only [mem_preimage,mem_Ioi,mem_union,mem_inter_iff,mem_compl_iff,hw,true_and,
        not_true_eq_false,false_and,or_false,D,mem_iUnion]
      constructor
      · intro hr
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hr
        exact ⟨q,hq,(st_limit hw).eventually (lt_mem_nhds hq')⟩
      · rintro ⟨q,hq,hq'⟩
        exact hq.trans_le (ge_of_tendsto (st_limit hw) (Eventually.mono hq' fun n hn => le_of_lt hn))
    · simp [st,hw]
  rw [he]
  exact ((mboundedAt hm).inter hd).union
    ((mboundedAt hm).compl.inter (measurableSet_lt measurable_const measurable_const))

lemma finite_ae (hm : ∀ n, Measurable (X n)) (hi : ∀ n, Integrable (X n) P)
    (hb : ∀ n, (∫ ω, |X n ω| ∂P) ≤ C) : ∀ᵐ w ∂law P, w ∈ boundedAt X := by
  apply ae_iff.mpr
  change law P (boundedAt X)ᶜ = 0
  suffices hz : (law P (boundedAt X)ᶜ).toReal = 0 from
    ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  change (law P).real (boundedAt X)ᶜ = 0
  apply le_antisymm _ measureReal_nonneg
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (C / (law P).real (boundedAt X)ᶜ)
  let A := fun n => {ω | |X n ω| ≤ (k:ℝ)}
  have hA : ∀ n, MeasurableSet (A n) := fun n => measurableSet_le (continuous_abs.measurable.comp (hm n)) measurable_const
  have hh := (event_real P (fun n => (hA n).compl)).const_mul (k:ℝ)
  rw [ev_compl] at hh
  refine (not_le_of_gt ((div_lt_iff₀ h).mp hk)) ?_
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
    (compl_subset_compl.mpr (show ev A ⊆ boundedAt X from fun _ hw => mem_iUnion.mpr ⟨k,hw⟩))) (Nat.cast_nonneg k))
  refine le_of_tendsto' hh fun n => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Nat.cast_nonneg k))
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => abs_nonneg (X n ω))
      (hi n).abs (k:ℝ)).trans (hb n))
  intro ω hω
  change ¬ |X n ω| ≤ (k:ℝ) at hω
  exact (not_le.mp hω).le

lemma tracks_st (hm : ∀ n, Measurable (X n)) (hi : ∀ n, Integrable (X n) P)
    (hb : ∀ n, (∫ ω, |X n ω| ∂P) ≤ C) : Tracks P X (st X) :=
  (finite_ae hm hi hb).mono fun _ h => st_limit h

lemma Tracks.standard (h : Tracks P X x) : st X =ᵐ[law P] x :=
  Eventually.mono h fun _ hw => st_eq hw

end StableHeat.Loeb
