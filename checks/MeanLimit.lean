import checks.BudgetAtEnd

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {V V₀ : ℕ → Track Ω} {ζ : ℕ → Ω → ℝ} {fees : ℕ → Fee Ω}

theorem mean_limit [IsFiniteMeasure Q] (hv : ∀ n, Trace Q ℱ T (V n) (V₀ n))
    (hm : ∀ n, Mean Q ℱ a T (V n) (fees n))
    (hh : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, agrees T (V n) X w)
    (hb : uniformOn Q T B V)
    (hi : Integrable D (roll Q a 0 T))
    (he : ∀ᵐ q ∂roll Q a 0 T, ∀ᶠ n in atTop, fees n q = D q)
    (hl : ∀ n, ∀ᵐ q ∂roll Q a 0 T, fees n q = 0 ∨ fees n q = D q) :
    Mean Q ℱ a T X D := by
  refine ⟨hi,fun s t hs hst ht W hw => ?_⟩
  have hle := roll_le Q a hs ht
  have h₁ := value_converges hv hh hb hs hst ht hw
  have h₂ := bill_converges hw (hi.mono_measure hle) (fun n => (hm n).on_span hs ht)
    (ae_mono hle he) (fun n => ae_mono hle (hl n))
  exact tendsto_nhds_unique (h₁.congr' (.of_forall fun n => (hm n).law _ _ hs hst ht W hw)) h₂

lemma zero_limit [IsFiniteMeasure Q] (hx : ∀ n, Process Q N T ρ (V n) (V₀ n) 0 (fees n))
    (hh : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, agrees T (V n) X w) (hb : uniformOn Q T B V) :
    Mean Q ℱ a T X 0 :=
  mean_limit (fun n => (hx n).trace) (fun n => (hx n).mean) hh hb
    (integrable_zero _ _ _) (ae_of_all _ fun _ => .of_forall fun _ => rfl)
    (fun _ => ae_of_all _ fun _ => Or.inl rfl)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.mean_limit
#print axioms StableHeat.Growth.Sampling.Quadratic.zero_limit

