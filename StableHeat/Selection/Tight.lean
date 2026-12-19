import StableHeat.Loeb.Tight

/-! An arbitrary family of starting parameters is allowed. A common finite bound on the mean measure gives tightness of all random measures. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → Ω → FiniteMeasure E} {x : Sample Ω → FiniteMeasure E}


variable [ProperSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]

omit [IsProbabilityMeasure P] in
lemma tight_family {ι : Type*} {X : ι → Ω → FiniteMeasure E} (hm : ∀ n, Measurable (X n))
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

