import checks.SignedPanel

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

def SectionInt (a T : ℝ) (D : Fee Ω) (w : Ω) :=
  (∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), Integrable (panel D (w,s)) (marks a)) ∧
    IntegrableOn (fun s => pace a D (w,s)) (Ioc (0:ℝ) T)

lemma fee_sections [SFinite Q] (hi : Integrable D (roll Q a 0 T)) :
    ∀ᵐ w ∂Q, SectionInt a T D w := by
  have he := pace_fubini hi
  exact (Measure.ae_ae_of_ae_prod he.1).and he.2.1.prod_right_ae

theorem signed_roll [SFinite Q] (hm : Measurable D)
    (hn : Integrable (lossPart D) (roll Q a 0 T)) (hk : Integrable W Q)
    (hs : ∀ᵐ w ∂Q, SectionInt a T D w ∧ debit a T D w ≤ W w) :
    Integrable D (roll Q a 0 T) := by
  have h₁ := fee_sections hn
  have h₂ := (debit_integral hn).1
  have hu : ∀ᵐ w ∂Q, Integrable (fun p => D (w,p)) (ticks a 0 T) ∧
      (∫ p, ‖D (w,p)‖ ∂ticks a 0 T) ≤ W w + 2*debit a T (lossPart D) w := by
    filter_upwards [hs,h₁] with w hw hh
    have hv := signed_section hw.1.1 hw.1.2 hh.2 hm
    exact ⟨hv.1,hv.2.trans_le (add_le_add hw.2 le_rfl)⟩
  rw [roll,integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨hu.mono fun _ hw => hw.1,(hk.add (h₂.const_mul 2)).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [hu] with w hw
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hw.2

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.fee_sections
#print axioms StableHeat.Growth.Sampling.Quadratic.signed_roll

