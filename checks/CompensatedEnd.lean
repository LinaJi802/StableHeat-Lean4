import checks.ContinuousGuard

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

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

lemma variation_cap [SFinite Q] (hi : Integrable D (roll Q a 0 T))
    (hc : Cutoff ℱ T (variationStop T (pace a D) n)) :
    ∀ᵐ w ∂Q, (∫ s in Ioc (0:ℝ) T,
      |pace a (paidUntil (variationStop T (pace a D) n) D) (w,s)|) ≤ n := by
  filter_upwards [built_continuous hc.time (pace_fubini hi).2.1.abs] with w hw
  simp_rw [pace_bound]
  rw [integral_upto hc]
  have h := guard_closed hc (w₀ := w) hw.neg (by simp [built])
  exact neg_le_neg_iff.mp h

lemma Process.bounded_net [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : Process Q N T ρ X X₀ D J) (C₀ : Balance N Q T ρ) (hd : MarkReal ℱ D)
    (hb : ∃ C : ℝ, ∀ᵐ w ∂Q, (∫ s in Ioc (0:ℝ) T, |pace a D (w,s)|) ≤ C) :
    TerminalIntegral Q N T ρ (net a T X D) J := by
  have ha := built_process N ρ C₀.time hd h.mean.int hb
  have hm := h.affine ha C₀ 1 (-1)
  rw [show mixFee 1 (-1) D D = 0 by funext q; simp [mixFee],
    show mixFee 1 (-1) J 0 = J by funext q; simp [mixFee]] at hm
  apply hm.free.same
  filter_upwards with w
  simp only [net,move,mix,one_mul,neg_one_mul,debit,built,Ioc_self,Measure.restrict_empty,
    integral_zero_measure]
  ring

lemma Process.local_net [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : Process Q N T ρ X X₀ D J) (C₀ : Balance N Q T ρ) (hd : MarkReal ℱ D)
    (hc : Cutoff ℱ T (variationStop T (pace a D) n)) :
    TerminalIntegral Q N T ρ (fun w =>
      X (variationStop T (pace a D) n w) w - X 0 w -
      built (pace a D) (variationStop T (pace a D) n w) w)
      (paidUntil (variationStop T (pace a D) n) J) :=
  ((h.stopped hc).bounded_net C₀ (hc.mark hd)
    ⟨n,variation_cap h.mean.int hc⟩).same (net_cut hc h.trace a D)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.variation_cap
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.bounded_net
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.local_net

