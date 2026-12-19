import checks.IntervalEvent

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

def receipts (N : Noise a P ℱ) (J : Fee Ω) (s t : ℝ) (w : Ω) :=
  tally N.N (markSpan s t) (fun q => ENNReal.ofReal (J q)) w

structure Counted (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (X : Track Ω) (J : Fee Ω) : Prop where
  mark : MarkReal ℱ J
  nonneg : ∀ q, 0 ≤ J q
  increasing : ∀ᵐ w ∂Q, MonotoneOn (fun t => X t w) (Icc 0 T)
  total : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    ∀ᵐ w ∂Q, ENNReal.ofReal (move X w s t) = receipts N J s t w

namespace Counted

lemma item (h : Counted Q N T X J) (C₀ : Balance N Q T ρ) :
    Measurable (impulse ρ J) ∧ ∀ q, 0 ≤ impulse ρ J q :=
  ⟨C₀.meas.meas.ennreal_toReal.mul h.mark.meas,
    fun q => mul_nonneg ENNReal.toReal_nonneg (h.nonneg q)⟩

lemma amount [SFinite Q] (h : Counted Q N T X J) (C₀ : Balance N Q T ρ)
    (hf : ∀ q, ρ q ≠ ∞) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hA : MeasurableSet[ℱ s] A) :
    (∫⁻ w in A, ENNReal.ofReal (move X w s t) ∂Q) =
      ∫⁻ q, ENNReal.ofReal (impulse ρ J q) ∂roll (Q.restrict A) a s t := by
  refine (lintegral_congr_ae (ae_restrict_of_ae (h.total _ _ hs hst ht))).trans ?_
  refine (interval_event C₀ hs ht hA h.mark.ofReal).trans ?_
  exact lintegral_congr fun q => by
    rw [impulse,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hf q)]

lemma mean [IsFiniteMeasure Q] (h : Counted Q N T X J) (C₀ : Balance N Q T ρ)
    (hf : ∀ q, ρ q ≠ ∞) (hx : Trace Q ℱ T X X₀) :
    Mean Q ℱ a T X (impulse ρ J) := by
  have hm (s t) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      ∀ᵐ w ∂Q, 0 ≤ move X w s t :=
    h.increasing.mono fun _ hw => sub_nonneg.mpr
      (hw ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst)
  obtain ⟨h₁,h₂⟩ := h.item C₀
  refine Mean.of_events hx ⟨h₁.aestronglyMeasurable,?_⟩ (fun s t hs hst ht A hA => ?_)
  · have he := h.amount C₀ hf le_rfl C₀.time le_rfl MeasurableSet.univ
    rw [Measure.restrict_univ] at he
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h₂),← he]
    exact (hasFiniteIntegral_iff_ofReal (hm _ _ le_rfl C₀.time le_rfl)).mp
      (move_int hx le_rfl C₀.time le_rfl).hasFiniteIntegral
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hm _ _ hs hst ht))
    (move_int hx hs hst ht).integrableOn.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h₂) h₁.aestronglyMeasurable,
    h.amount C₀ hf hs hst ht hA]

end Counted

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Counted.amount
#print axioms StableHeat.Growth.Sampling.Quadratic.Counted.mean

