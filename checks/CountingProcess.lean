import checks.EarlierCount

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

lemma collected_adapted (N : Noise a P ℱ) (hm : MarkReal ℱ J) (s : ℝ) :
    Measurable[ℱ s] (collected N J s) :=
  (receipts_meas N hm s).ennreal_toReal

lemma collected_trace (hm : MarkReal ℱ J) (ht : ∀ᵐ w ∂Q, FiniteTotal N J T w)
    (hb : ∀ᵐ w ∂Q, collected N J T w ≤ B) :
    Trace Q ℱ T (collected N J) (oldCollected N J) := by
  refine ⟨⟨B,?_⟩,fun s _ => collected_adapted N hm s,earlier_count N hm,?_,?_⟩
  · filter_upwards [ht,hb] with w hw h t hs
    rw [abs_of_nonneg (show 0 ≤ collected N J t w from ENNReal.toReal_nonneg)]
    exact (hw.increasing hs ⟨hs.1.trans hs.2,le_rfl⟩ hs.2).trans h
  · exact ht.mono fun _ hw _ hs => hw.right hs.2
  exact ht.mono fun _ hw _ hs => hw.left hs.2

theorem counted_process [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞) (hm : MarkReal ℱ J)
    (hn : ∀ q, 0 ≤ J q) (ht : ∀ᵐ w ∂Q, FiniteTotal N J T w)
    (hb : ∀ᵐ w ∂Q, collected N J T w ≤ B) :
    Process Q N T ρ (collected N J) (oldCollected N J) (impulse ρ J) J := by
  have hx := collected_trace hm ht hb
  have hc := counted hm hn ht
  refine Process.of_increasing C₀ hx ⟨hm,?_⟩ (hc.mean C₀ hf hx) hc.increasing
  filter_upwards [ht,C₀.ac.ae_le N.simple_marks] with w hw hs p hp hn
  exact hw.single hs hp hn

lemma FiniteTotal.of_le (N : Noise a P ℱ) (hm : MarkReal ℱ J) (hn : ∀ q, 0 ≤ J q)
    (hf : receipts N J 0 T w < ∞) : FiniteTotal N J T w :=
  ⟨hm.meas.comp (measurable_prodMk_left (x := w)), fun _ => hn _,hf.ne⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.collected_trace
#print axioms StableHeat.Growth.Sampling.Quadratic.counted_process
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.of_le

