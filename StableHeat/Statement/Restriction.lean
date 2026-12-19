import StableHeat.Statement.Interval
import StableHeat.Statement.Weak

/-! Restriction of the global weak equation to a bounded interval. -/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory ProbabilityTheory Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {N : Rain a P 𝓖} {μ η : FiniteMeasure ℝ} {X Y : Process Ω} {u v : SpaceDensity Ω}
  {T : ℝ≥0}

lemma cadlag_min {E : Type*} [TopologicalSpace E] {g : ℝ≥0 → E}
    (h : IsCadlag g) (T : ℝ≥0) : IsCadlag (fun t => g (min t T)) := by
  constructor
  · intro r
    unfold ContinuousWithinAt
    dsimp only
    rcases lt_or_ge r T with hr|hr
    · rw [min_eq_left hr.le]
      refine (h.isRightContinuous r).tendsto.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht
      rw [min_eq_left (le_of_lt ht)]
    rw [min_eq_right hr]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [min_eq_right (hr.trans (le_of_lt ht))]
  intro r
  rcases le_or_gt r T with hr|hr
  · obtain ⟨l,hl⟩ := h.tendsto_nhdsLT r
    refine ⟨l,hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [min_eq_left ((le_of_lt ht).trans hr)]
  refine ⟨g T,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with t ht
  rw [min_eq_right (le_of_lt ht)]

lemma predictable_zeroAfter (h : PredictableDensity 𝓖 u) (T : ℝ≥0) :
    PredictableDensity 𝓖 (zeroAfter T u) := by
  have hm : MeasurableSet[𝓖.predictable] {p : ℝ≥0 × Ω | p.1 ≤ T} := by
    have H := measurableSet_predictable_Ioi_prod (𝓕 := 𝓖) (i := T)
      (MeasurableSet.univ (α := Ω))
    convert H.compl using 1
    ext p
    simp
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓖.predictable
  unfold PredictableDensity at h ⊢
  exact Measurable.ite (p := fun p : (ℝ≥0 × Ω) × ℝ => p.1.1 ≤ T)
    (measurable_fst hm) h (measurable_const (a := (0:ℝ)))

theorem Equation.restrict (h : Equation N μ X u) (T : ℝ≥0) : EquationOn T N μ X u := by
  obtain ⟨ha,hc,hn,hp,hr,he⟩ := h
  exact ⟨fun t _ => ha t,hc.mono (fun _ hw => cadlag_min hw T),fun t _ => hn t,
    predictable_zeroAfter hp T,hr.mono (fun _ hw _ => hw),fun φ hf t _ => he φ hf.1 hf.2 t⟩

theorem restricted_equation [IsProbabilityMeasure P] (ha : a ∈ Ioo (1:ℝ) 2)
    (h : WeakEquation N μ X u) (T : ℝ≥0) : EquationOn T N μ X u :=
  ((fixed_times_iff ha).mpr h).restrict T

end StableHeat.Statement
