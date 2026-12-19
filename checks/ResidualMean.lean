import checks.BoundResidual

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

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable (h : StoppedLaw Q N T ρ τ X X₀ D J)
  (g : Comparison Q N T ρ τ X X₀ D U U₀ E I)

variable [IsFiniteMeasure Q]
  (hw : Weight ℱ Q s W) (hk : Integrable W' Q)
  (hb : ∀ᵐ w ∂Q, SectionInt a T (tagged W s τ (charge ρ D J)) w ∧
    debit a T (tagged W s τ (charge ρ D J)) w ≤ W' w)

include h g hw hk hb in
lemma last_budget :
    Integrable (fun w => W' w - debit a T (tagged W s τ E) w) Q ∧
    ∀ᵐ w ∂Q, SectionInt a T (impulse ρ (tagged W s τ (J-I))) w ∧
      debit a T (impulse ρ (tagged W s τ (J-I))) w =
        debit a T (tagged W s τ (charge ρ D J)) w - debit a T (tagged W s τ E) w ∧
      debit a T (impulse ρ (tagged W s τ (J-I))) w ≤ W' w - debit a T (tagged W s τ E) w := by
  have hi := tagged_int hw h.cut g.law.mean.int
  refine ⟨hk.sub (debit_integral hi).1,?_⟩
  filter_upwards [hb,fee_sections hi,Measure.ae_ae_of_ae_prod
    (last_offset (J := J) g W s)] with w hh he hx
  have hy := hh.1.diff he hx
  exact ⟨hy.1,hy.2,hy.2.trans_le (by gcongr; exact hh.2)⟩

omit [IsFiniteMeasure Q] in
lemma change_mean (h₁ : Centered Q W) (h₂ : W =ᵐ[Q] W') : Centered Q W' :=
  ⟨h₁.int.congr h₂,(integral_congr_ae h₂.symm).trans h₁.zero⟩

include h hw hk hb in
lemma StoppedLaw.center [IsProbabilityMeasure P] (C₀ : Balance N Q T ρ)
    (hf : ∀ q, ρ q ≠ ∞) (hs : s ∈ Icc (0:ℝ) T)
    (hw₁ : ∀ᵐ w ∂Q, W w ∈ Icc (0:ℝ) 1)
    (hl : ∀ᵐ w ∂Q, W w ≠ 0 → s < τ w → -C ≤ X (τ w) w) :
    Centered Q (fun w => observedMove W s τ X w -
      debit a T (tagged W s τ (charge ρ D J)) w) := by
  obtain ⟨U,U₀,E,I,g⟩ := h.model
  obtain ⟨B,hB⟩ := last_lower h g hs.1 hw₁ hl
  have hp := last_receipts h g C₀ W hs.1
  have hq := last_budget h g hw hk hb
  have hr := signed_balance (J := tagged W s τ (J-I)) C₀ hf (tagged_mark hw.past h.cut (h.mark.sub g.law.points.mark))
    (hp.mono fun _ e => e.1) (hp.mono fun _ e => e.2) hB hq.1
    (hq.2.mono fun _ e => ⟨e.1,e.2.2⟩)
  refine change_mean ((g.law.mean.tagged g.law.trace h.cut hs hw).add hr.2) ?_
  filter_upwards [hq.2] with w e
  rw [e.2.1,lastPay]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.last_budget
#print axioms StableHeat.Growth.Sampling.Quadratic.change_mean
#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.center

