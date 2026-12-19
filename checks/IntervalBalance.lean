import checks.TestAlgebra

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
variable {K : Ω × Mark → ℝ≥0∞}

def limitMarks (s t : ℝ) (K : Ω × Mark → ℝ≥0∞) (q : Ω × Mark) :=
  (markSpan s t).indicator (fun p => K (q.1,p)) q.2

lemma limited (hk : MarkTest ℱ K) (s t : ℝ) : MarkTest ℱ (limitMarks s t K) := by
  let _ := pred ℱ
  have hm : MeasurableSet {p : Entry Ω | p.1.1 ∈ Ioc s t} :=
    ((past_time ℱ).comp measurable_fst) measurableSet_Ioc
  exact Measurable.indicator hk hm

omit m in
lemma tally_span (M : Ω → Measure Mark) (hs : 0 ≤ s) (ht : t ≤ T)
    (K : Ω × Mark → ℝ≥0∞) (w : Ω) :
    tally M (markSpan 0 T) (limitMarks s t K) w = tally M (markSpan s t) K w := by
  have hi : markSpan s t ⊆ markSpan 0 T := fun _ hp => Ioc_subset_Ioc hs ht hp
  simp only [tally,limitMarks]
  rw [lintegral_indicator (markSpan_meas s t),Measure.restrict_restrict_of_subset hi]

lemma interval_balance (C₀ : Balance N Q T ρ) (hs : 0 ≤ s) (ht : t ≤ T)
    (hk : MarkTest ℱ K) :
    (∫⁻ w, tally N.N (markSpan s t) K w ∂Q) = ∫⁻ q, ρ q * K q ∂roll Q a s t := by
  have hh : ρ * limitMarks s t K = limitMarks s t (ρ * K) := by
    funext q
    by_cases h : q.2 ∈ markSpan s t <;> simp [limitMarks,h]
  have hv := C₀.full (limited hk s t)
  rw [hh] at hv
  simp_rw [tally_span _ hs ht] at hv
  refine hv.trans ?_
  rw [roll,ticks_eq hs ht,lintegral_prod (fun q => ρ q * K q) (C₀.meas.meas.mul hk.meas).aemeasurable,
    Measure.restrict_restrict_of_subset (show markSpan s t ⊆ markSpan 0 T from
      fun _ hp => Ioc_subset_Ioc hs ht hp)]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.limited
#print axioms StableHeat.Growth.Sampling.Quadratic.tally_span
#print axioms StableHeat.Growth.Sampling.Quadratic.interval_balance

