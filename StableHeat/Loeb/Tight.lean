import StableHeat.Loeb.Read

/-! A common finite bound on the mean measure gives tightness of all random measures. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → Ω → FiniteMeasure E} {x : Sample Ω → FiniteMeasure E}


def weightAt (k : ℕ) : ℝ≥0 := 1/(k+1)
lemma weightAt_pos (k) : 0 < weightAt k := by unfold weightAt; positivity
lemma weightAt_zero : Tendsto weightAt atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable [ProperSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]

lemma tails (ν : Measure E) [IsFiniteMeasure ν] {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ ν Kᶜ ≤ ε := by
  let x : E := Classical.arbitrary E
  let K := fun n : ℕ => Metric.closedBall x (n : ℝ)
  have hm : Monotone K := fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  have heq : (⋂ n, (K n)ᶜ) = ∅ := by
    rw [← compl_iUnion,Metric.iUnion_closedBall_nat,compl_univ]
  have hh := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => (K n)ᶜ)
    (fun n => (Metric.isClosed_closedBall (x := x) (ε := (n:ℝ))).measurableSet.compl.nullMeasurableSet)
    (show Antitone (fun n => (K n)ᶜ) from fun _ _ h => compl_subset_compl.mpr (hm h))
    ⟨0,measure_ne_top _ _⟩
  rw [heq,measure_empty] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (ge_mem_nhds he)).exists
  exact ⟨K n,isCompact_closedBall _ _,hn⟩

omit [ProperSpace E] [Nonempty E] [IsProbabilityMeasure P] [IsFiniteMeasure ν] [BorelSpace E] [MetricSpace E] in
lemma mass_markov {F : Ω → FiniteMeasure E} {A : Set E} {c b : ℝ≥0}
    (hf : Measurable F) (hA : MeasurableSet A)
    (he : (∫⁻ ω, (F ω : Measure E) A ∂P) ≤ ν A) (hc : 0 < c)
    (hb : ν A ≤ (b:ℝ≥0∞)*c) :
    P {ω | F ω A ≤ c}ᶜ ≤ (b:ℝ≥0∞) := by
  have hm := (Measure.measurable_coe hA).comp (measurable_subtypeVal.comp hf)
  have hp := (ENNReal.coe_pos.mpr hc).ne'
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hm.aemeasurable hp
    ENNReal.coe_ne_top).trans ((ENNReal.div_le_iff hp ENNReal.coe_ne_top).mpr (he.trans hb)))
  intro ω hw
  change (c:ℝ≥0∞) ≤ (F ω : Measure E) A
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_le_coe]
  exact (not_le.mp (show ¬ F ω A ≤ c from hw)).le

omit [ProperSpace E] [Nonempty E] [BorelSpace E] [MetricSpace E] in
lemma mevent {A : Set E} (hA : MeasurableSet A) (c : ℝ≥0) :
    MeasurableSet {μ : FiniteMeasure E | μ A ≤ c} := by
  simp_rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact measurableSet_le ((Measure.measurable_coe hA).comp measurable_subtypeVal) measurable_const

omit [IsProbabilityMeasure P] in
lemma tight (hm : ∀ n, Measurable (X n))
    (he : ∀ n A, MeasurableSet A → (∫⁻ ω, (X n ω : Measure E) A ∂P) ≤ ν A)
    {ε : ℝ≥0} (hp : 0 < ε) :
    ∃ K : Set (FiniteMeasure E), IsCompact K ∧ MeasurableSet K ∧
      ∀ n, P (X n ⁻¹' K)ᶜ ≤ (ε:ℝ≥0∞)+ε := by
  have hp' := (ENNReal.coe_pos.mpr hp).ne'
  obtain ⟨b,hb,hs⟩ := ENNReal.exists_pos_sum_of_countable hp' ℕ
  choose K hK hk using fun n => tails ν
    (ENNReal.mul_pos (ENNReal.coe_pos.mpr (hb n)).ne' (ENNReal.coe_pos.mpr (weightAt_pos n)).ne')
  let C := (ν univ / (ε:ℝ≥0∞)).toNNReal + 1
  have hc : 0 < C := by unfold C; positivity
  have hs' : ν univ ≤ (ε:ℝ≥0∞)*C := by
    rw [mul_comm,← ENNReal.div_le_iff hp' ENNReal.coe_ne_top]
    unfold C
    rw [ENNReal.coe_add,ENNReal.coe_toNNReal (ENNReal.div_ne_top (measure_ne_top _ _) hp')]
    exact le_self_add
  refine ⟨_,isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C weightAt_zero hK
      (.inl inferInstance),?_,fun n => ?_⟩
  · refine (mevent (E := E) MeasurableSet.univ C).inter (s₂ := {μ : FiniteMeasure E | ∀ n, μ (K n)ᶜ ≤ weightAt n}) ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => mevent (hK n).measurableSet.compl (weightAt n)
  · let A := {ω | X n ω univ ≤ C}
    let B := fun i => {ω | X n ω (K i)ᶜ ≤ weightAt i}
    refine le_trans (measure_mono (show _ ⊆ Aᶜ ∪ ⋃ i, (B i)ᶜ from ?_)) ((measure_union_le _ _).trans
      (add_le_add (mass_markov (hm n) MeasurableSet.univ (he n _ MeasurableSet.univ) hc hs')
        ((measure_iUnion_le _).trans ((tsum_le_tsum fun i =>
          mass_markov (hm n) (hK i).measurableSet.compl (he n _ (hK i).measurableSet.compl)
            (weightAt_pos i) (hk i)).trans hs.le))))
    intro ω hw
    by_cases h : ω ∈ A
    · right
      have hu : ¬ ∀ i, ω ∈ B i := fun hh => hw ⟨h,hh⟩
      exact mem_iUnion.mpr (not_forall.mp hu)
    · exact Or.inl h

end StableHeat.Loeb
