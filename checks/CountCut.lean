import checks.CountingProcess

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

variable {τ : Ω → ℝ}

lemma receipts_until (τ : Ω → ℝ) (N : Noise a P ℱ) (J : Fee Ω) (t : ℝ) (w : Ω) :
    receipts N (paidUntil τ J) 0 t w = receipts N J 0 (min t (τ w)) w := by
  let S := {p : Mark | p.1 ≤ τ w}
  have hm : MeasurableSet S := measurable_fst measurableSet_Iic
  have he : S ∩ markSpan 0 t = markSpan 0 (min t (τ w)) := by
    ext p
    exact ⟨fun h => ⟨h.2.1,le_min h.2.2 h.1⟩,
      fun h => ⟨h.2.trans (min_le_right _ _),h.1,h.2.trans (min_le_left _ _)⟩⟩
  have hu : (fun p => ENNReal.ofReal (paidUntil τ J (w,p))) =
      S.indicator (fun p => ENNReal.ofReal (J (w,p))) := by
    funext p
    by_cases h : p.1 ≤ τ w <;> simp [S,h,paidUntil]
  unfold receipts tally
  rw [hu,lintegral_indicator hm,Measure.restrict_restrict hm,he]

lemma collected_until (τ : Ω → ℝ) (N : Noise a P ℱ) (J : Fee Ω) (t : ℝ) (w : Ω) :
    collected N (paidUntil τ J) t w = collected N J (min t (τ w)) w :=
  congrArg ENNReal.toReal (receipts_until τ N J t w)

omit m in
lemma paid_nn (τ : Ω → ℝ) (hn : ∀ q, 0 ≤ J q) : ∀ q, 0 ≤ paidUntil τ J q :=
  fun q => by unfold paidUntil; split; exact hn _; exact le_rfl

theorem counted_cut [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞) (hm : MarkReal ℱ J)
    (hn : ∀ q, 0 ≤ J q) (ht : ∀ᵐ w ∂Q, FiniteTotal N J T w)
    (hc : Cutoff ℱ T τ) (hb : ∀ᵐ w ∂Q, collected N J (τ w) w ≤ B) :
    Process Q N T ρ (collected N (paidUntil τ J)) (oldCollected N (paidUntil τ J))
      (impulse ρ (paidUntil τ J)) (paidUntil τ J) := by
  apply counted_process C₀ hf (hc.mark hm) (paid_nn τ hn) (B := B)
  · filter_upwards [ht] with w hw
    refine FiniteTotal.of_le N (hc.mark hm) (paid_nn τ hn) ?_
    rw [receipts_until]
    exact lt_top_iff_ne_top.mpr (hw.sub le_rfl (min_le_left _ _))
  filter_upwards [hb] with w hw
  rwa [collected_until,min_eq_right (hc.range w).2]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.receipts_until
#print axioms StableHeat.Growth.Sampling.Quadratic.collected_until
#print axioms StableHeat.Growth.Sampling.Quadratic.counted_cut

