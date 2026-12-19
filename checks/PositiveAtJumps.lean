import checks.SignedCost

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

lemma positive_from_marks [IsProbabilityMeasure P] (C₀ : Balance N Q T ρ)
    (hs : 0 ≤ s) (ht : t ≤ T) (hm : MarkReal ℱ J)
    (he : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc s t → N.N w {p} ≠ 0 → 0 ≤ J (w,p)) :
    0 ≤ᵐ[roll Q a s t] impulse ρ J := by
  have hn := (hm.unary (f := fun x => -x) measurable_id'.neg).ofReal
  have hh : (∫⁻ w, tally N.N (markSpan s t) (fun q => ENNReal.ofReal (-J q)) w ∂Q) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero_fun
    filter_upwards [he,C₀.ac.ae_le N.simple_marks] with w hw hu
    unfold tally
    refine (lintegral_congr_ae ?_).trans (lintegral_zero_fun (μ := (N.N w).restrict _))
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem (markSpan_meas s t)] with p hp hs
    exact ENNReal.ofReal_eq_zero.mpr
      (neg_nonpos.mpr (hw _ hs (hp.2.1.trans_ne one_ne_zero)))
  rw [interval_balance C₀ hs ht hn] at hh
  have hme : Measurable (fun q => ρ q * ENNReal.ofReal (-J q)) :=
    C₀.meas.meas.mul hn.meas
  filter_upwards [(lintegral_eq_zero_iff hme).mp hh] with q hq
  change 0 ≤ (ρ q).toReal * J q
  rcases mul_eq_zero.mp hq with he|he
  · simp [he]
  exact mul_nonneg ENNReal.toReal_nonneg (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp he))

lemma Claim.positive [IsProbabilityMeasure P] (h : Claim Q N W s t F J c)
    (C₀ : Balance N Q T ρ) (hs : 0 ≤ s) (ht : t ≤ T)
    (hf : ∀ᵐ w ∂Q, Fine s t (F w)) : 0 ≤ᵐ[roll Q a s t] impulse ρ J := by
  apply positive_from_marks C₀ hs ht h.mark
  filter_upwards [h.jumps,hf] with w hw hv p hp hn
  exact ge_of_tendsto (hw p hp hn) (Eventually.of_forall (term_nn hv hp))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.positive_from_marks
#print axioms StableHeat.Growth.Sampling.Quadratic.Claim.positive

