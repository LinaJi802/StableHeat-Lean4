import checks.IncreasingLaw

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

lemma interval_event [SFinite Q] (C₀ : Balance N Q T ρ) (hs : 0 ≤ s) (ht : t ≤ T)
    (hA : MeasurableSet[ℱ s] A) (hk : MarkTest ℱ R) :
    (∫⁻ w in A, tally N.N (markSpan s t) R w ∂Q) =
      ∫⁻ q, ρ q * R q ∂roll (Q.restrict A) a s t := by
  classical
  let K := fun q : Ω × Mark => if s < q.2.1 ∧ q.1 ∈ A then R q else 0
  have hm : MarkTest ℱ K := by
    let _ := pred ℱ
    have he : MeasurableSet (Ioi s ×ˢ A) :=
      MeasurableSpace.measurableSet_generateFrom ⟨s,A,hA,rfl⟩
    exact Measurable.ite (measurable_fst he) hk measurable_const
  have hh := interval_balance C₀ hs ht hm
  have he : tally N.N (markSpan s t) K = A.indicator (tally N.N (markSpan s t) R) := by
    funext w
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (markSpan_meas s t)] with p hp
      exact ite_eq_left ⟨hp.1,hw⟩
    · simp [tally,K,hw]
  rw [he,lintegral_indicator (ℱ.le _ _ hA)] at hh
  rw [hh,roll,roll,Measure.restrict_prod_eq_prod_univ,
    ← lintegral_indicator ((ℱ.le _ _ hA).prod MeasurableSet.univ)]
  apply lintegral_congr_ae
  filter_upwards [roll_time Q a s t] with q hq
  by_cases hw : q.1 ∈ A <;> simp [K,hq.1,hw]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.interval_event

