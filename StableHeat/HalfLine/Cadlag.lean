import StableHeat.HalfLine.Filtration

/-! Càdlàg paths on the half-line are exactly those admitting a càdlàg extension constant before zero. -/
noncomputable section
namespace StableHeat.HalfLine
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

variable {E : Type*} [TopologicalSpace E]

lemma cadlag_down {f : ℝ → E} (hf : IsCadlag f) :
    IsCadlag (fun t : ℝ≥0 => f t) := by
  constructor
  · intro r
    have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) (𝓝[>] r) (𝓝[>] (r:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,
        self_mem_nhdsWithin⟩
    exact (hf.isRightContinuous r).tendsto.comp ht
  intro r
  have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) (𝓝[<] r) (𝓝[<] (r:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,self_mem_nhdsWithin⟩
  obtain ⟨l,hl⟩ := hf.tendsto_nhdsLT r
  exact ⟨l,hl.comp ht⟩

lemma cadlag_up {f : ℝ≥0 → E} (hf : IsCadlag f) :
    IsCadlag (fun t : ℝ => f t.toNNReal) := by
  constructor
  · intro r
    rcases le_or_gt 0 r with hr|hr
    · have ht : Tendsto Real.toNNReal (𝓝[>] r) (𝓝[>] r.toNNReal) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousWithinAt,
          (eventually_mem_nhdsWithin).mono fun _ h => (Real.toNNReal_lt_toNNReal_iff_of_nonneg hr).mpr h⟩
      exact (hf.isRightContinuous _).tendsto.comp ht
    unfold ContinuousWithinAt
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht
    rw [Real.toNNReal_eq_zero.mpr hr.le,Real.toNNReal_eq_zero.mpr (le_of_lt ht)]
  intro r
  rcases le_or_gt r 0 with hr|hr
  · refine ⟨f 0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.toNNReal_eq_zero.mpr ((le_of_lt ht).trans hr)]
  have ht : Tendsto Real.toNNReal (𝓝[<] r) (𝓝[<] r.toNNReal) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ h => (Real.toNNReal_lt_toNNReal_iff hr).mpr h⟩
  obtain ⟨l,hl⟩ := hf.tendsto_nhdsLT r.toNNReal
  exact ⟨l,hl.comp ht⟩

theorem cadlag_iff {f : ℝ≥0 → E} :
    IsCadlag f ↔ IsCadlag (fun t : ℝ => f (max t 0).toNNReal) := by
  constructor
  · intro h
    have he (t : ℝ) : (max t 0).toNNReal = t.toNNReal := Real.toNNReal_coe (r := t.toNNReal)
    simpa only [he] using cadlag_up h
  · intro h
    simpa using cadlag_down h

end StableHeat.HalfLine

