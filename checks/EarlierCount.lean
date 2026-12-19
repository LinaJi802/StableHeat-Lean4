import checks.ReceiptsSum

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {R : Ω × Mark → ℝ≥0∞}

variable {w : Ω} {p : Mark} {ν : Measure Mark}

lemma prior_gate {V : Ω → ℝ≥0∞} (hm : Measurable[ℱ s] V) :
    Measurable[pred ℱ] (fun q : ℝ × Ω => if s < q.1 then V q.2 else 0) := by
  intro A hA
  have hh : MeasurableSet[pred ℱ] (Ioi s ×ˢ (V ⁻¹' A)) :=
    MeasurableSpace.measurableSet_generateFrom ⟨s,V ⁻¹' A,hm hA,rfl⟩
  have he : MeasurableSet[pred ℱ] {q : ℝ × Ω | s < q.1} := past_time ℱ measurableSet_Ioi
  by_cases h : 0 ∈ A
  · convert hh.union he.compl using 1
    ext q
    by_cases hi : s < q.1 <;> simp [hi,h]
  · convert hh using 1
    ext q
    by_cases hi : s < q.1 <;> simp [hi,h]

lemma receipts_meas (N : Noise a P ℱ) (hm : MarkReal ℱ J) (t : ℝ) :
    Measurable[ℱ t] (receipts N J 0 t) := by
  by_cases h : 0 ≤ t
  · exact (count_reader N).full h hm.ofReal
  have he : markSpan 0 t = ∅ :=
    eq_empty_of_forall_notMem fun _ hp => h (hp.1.le.trans hp.2)
  have hr : receipts N J 0 t = fun _ => 0 := by
    funext w
    simp [receipts,tally,he]
  rw [hr]
  exact measurable_const

lemma before_rational (N : Noise a P ℱ) (J : Fee Ω) (q : ℝ × Ω) :
    tally N.N (spanBefore q.1) (fun u => ENNReal.ofReal (J u)) q.2 =
      ⨆ b : ℚ, if (b:ℝ) < q.1 then receipts N J 0 b q.2 else 0 := by
  let S := fun b : ℚ => if (b:ℝ) < q.1 then markSpan 0 b else ∅
  have hd : Directed (· ⊆ ·) S := by
    intro b c
    by_cases hb : (b:ℝ) < q.1
    · by_cases hc : (c:ℝ) < q.1
      · have hm : ((max b c : ℚ):ℝ) < q.1 := by rw [Rat.cast_max]; exact max_lt hb hc
        refine ⟨max b c,?_⟩
        simp only [S,ite_eq_left hb,ite_eq_left hc,ite_eq_left hm,Rat.cast_max]
        exact ⟨fun _ h => Ioc_subset_Ioc_right (le_max_left _ _) h,
          fun _ h => Ioc_subset_Ioc_right (le_max_right _ _) h⟩
      exact ⟨b,Subset.rfl,by simp [S,hc]⟩
    exact ⟨c,by simp [S,hb],Subset.rfl⟩
  have he : spanBefore q.1 = ⋃ b, S b := by
    ext p
    rw [mem_iUnion]
    constructor
    · intro hp
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hp.2
      exact ⟨b,by rw [show S b = markSpan 0 b from ite_eq_left hb'];exact ⟨hp.1,hb.le⟩⟩
    rintro ⟨b,hb⟩
    unfold S at hb
    split at hb
    next h => exact ⟨hb.1,hb.2.trans_lt h⟩
    · exact hb.elim
  rw [tally,he,setLIntegral_iUnion_of_directed _ hd]
  exact iSup_congr fun b => by
    by_cases hb : (b:ℝ) < q.1 <;> simp [S,hb,receipts,tally]

lemma earlier_count (N : Noise a P ℱ) (hm : MarkReal ℱ J) :
    Earlier ℱ (oldCollected N J) := by
  let _ := pred ℱ
  unfold Earlier oldCollected
  simp_rw [before_rational]
  exact (Measurable.iSup fun b : ℚ => prior_gate (receipts_meas N hm b)).ennreal_toReal

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.receipts_meas
#print axioms StableHeat.Growth.Sampling.Quadratic.earlier_count

