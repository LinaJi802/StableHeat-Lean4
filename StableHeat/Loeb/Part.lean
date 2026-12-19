import StableHeat.Loeb.Tight

/-! Simultaneous weak convergence and preservation of adaptedness. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
variable {Ω : Type*} {r : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → Ω → FiniteMeasure E} {x : Sample Ω → FiniteMeasure E}


lemma part_on {D : Set (Sample Ω)} (hD : MeasurableSet D) (hm : ∀ n, Measurable (X n))
    (hl : ∀ w ∈ D, ∃ μ, Tendsto (fun n => X n (w.get n)) L (𝓝 μ)) :
    ∃ f : Sample Ω → FiniteMeasure E, Measurable f ∧
      ∀ w ∈ D, Tendsto (fun n => X n (w.get n)) L (𝓝 (f w)) := by
  classical
  let f := fun w => if h : w ∈ D then (hl w h).choose else 0
  have hf : ∀ w ∈ D, Tendsto (fun n => X n (w.get n)) L (𝓝 (f w)) := by
    intro w hw
    rw [show f w = _ from dite_eq_left hw]
    exact (hl w hw).choose_spec
  refine ⟨f,measure_meas fun g => ?_,hf⟩
  let Y := fun n ω => readTest g (X n ω)
  have he : (fun w => readTest g (f w)) = D.indicator (st Y) := by
    ext w
    by_cases hw : w ∈ D
    · rw [indicator_of_mem hw]
      exact (st_eq (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hf w hw) g)
        (X := Y) (w := w)).symm
    · simp [f,hw,readTest]
  rw [he]
  exact (mst fun n => (meval g).comp (hm n)).indicator hD

variable [ProperSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]

theorem part (hr : r ≤ m) (hm : ∀ n, Measurable[r] (X n))
    (he : ∀ n A, MeasurableSet A → (∫⁻ ω, (X n ω : Measure E) A ∂P) ≤ ν A) :
    ∃ f : Sample Ω → FiniteMeasure E, Measurable[sigma r] f ∧ Tracks P X f := by
  choose K hc hk hp using fun n => tight (fun i => (hm i).mono hr le_rfl) he (weightAt_pos n)
  let D := fun k => ev fun n => X n ⁻¹' K k
  have hD : MeasurableSet[sigma r] (⋃ k, D k) :=
    MeasurableSet.iUnion fun k => mev fun n => hm n (hk k)
  have hu : ∀ᵐ w ∂law P, w ∈ ⋃ k, D k := by
    apply ae_iff.mpr
    change law P (⋃ k, D k)ᶜ = 0
    have ht := ENNReal.tendsto_coe.mpr weightAt_zero
    rw [ENNReal.coe_zero] at ht
    have hu := ht.add ht
    rw [zero_add] at hu
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' hu fun k => ?_)
    refine (measure_mono (compl_subset_compl.mpr (subset_iUnion D k))).trans ?_
    have hh := event P (fun n => ((hm n).mono hr le_rfl (hk k)).compl)
    rw [ev_compl] at hh
    exact le_of_tendsto' hh (hp k)
  have hl : ∀ w ∈ ⋃ k, D k, ∃ μ, Tendsto (fun n => X n (w.get n)) L (𝓝 μ) := by
    intro w hw
    obtain ⟨k,hk'⟩ := mem_iUnion.mp hw
    obtain ⟨x,_,hx⟩ := compact_limit (f := fun n => X n (w.get n)) (hc k) hk'
    exact ⟨x,hx⟩
  obtain ⟨f,hf,hf'⟩ := part_on (m := r) hD hm hl
  exact ⟨f,hf,hu.mono hf'⟩

end StableHeat.Loeb
