import checks.ExhaustValues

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

omit m in
lemma second_zero (ρ : Ω × Mark → ℝ≥0∞) (X₀ : Track Ω) (J : Fee Ω) :
    secondBill ρ X₀ 0 J = bracket ρ J := by
  funext q
  simp [secondBill]

lemma Process.end_budget [IsFiniteMeasure Q] (hx : Process Q N T ρ X X₀ 0 J)
    (ht : 0 ≤ T) (hb : ∀ᵐ w ∂Q, |X T w| ≤ B) :
    Budget (roll Q a 0 T) (bracket ρ J) (∫ _w, B^2 ∂Q) := by
  refine ⟨ae_of_all _ fun q => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _),hx.energy,?_⟩
  have hh := hx.square.law 0 T le_rfl ht le_rfl _ (Weight.const ℱ Q 0 1)
  simp only [second_zero,value,bill,one_mul] at hh
  rw [← hh]
  apply integral_mono_ae (move_int hx.trace.square le_rfl ht le_rfl) (integrable_const _)
  filter_upwards [hb] with w hw
  exact (sub_le_self _ (sq_nonneg _)).trans (by
    simpa only [sq_abs,mainSquare] using pow_le_pow_left₀ (abs_nonneg _) hw 2)

lemma bound_sequence [IsFiniteMeasure Q] (C₀ : Balance N Q T ρ)
    (hx : ∀ n, Process Q N T ρ (V n) (V₀ n) 0 (fees n))
    (hb : uniformOn Q T B V) (hj : MarkReal ℱ J)
    (he : ∀ᵐ q ∂roll Q a 0 T, ∀ᶠ n in atTop, fees n q = J q) :
    Integrable (bracket ρ J) (roll Q a 0 T) := by
  have hh n := (hx n).end_budget C₀.time
    ((hb n).mono fun _ hw => hw T ⟨C₀.time,le_rfl⟩)
  have hm : MarkReal ℱ (bracket ρ J) :=
    (mark_rate C₀.meas).mul (hj.unary (f := fun x => x^2) (by fun_prop))
  refine (fatou_cap hh hm.meas.aemeasurable
    (ae_of_all _ fun q => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) ?_).int
  filter_upwards [he] with q hq
  filter_upwards [hq] with n hn
  simp [bracket,impulse,hn]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Process.end_budget
#print axioms StableHeat.Growth.Sampling.Quadratic.bound_sequence

