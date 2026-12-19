import checks.FiniteCompensator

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


open Joint

lemma box_bracket (hv : Integrable (bracket ρ J) (roll Q a 0 T)) (n : ℕ) :
    Integrable (bracket ρ (boxFee n J)) (roll Q a 0 T) := by
  refine (hv.indicator (inBand_meas Ω n)).congr ?_
  filter_upwards with q
  by_cases h : q ∈ inBand Ω n <;> simp [boxFee,bracket,impulse,h]

lemma box_cost (C₀ : Balance N Q T ρ) (ha : a ∈ Ioo (1:ℝ) 2) (hf : ∀ q, ρ q ≠ ∞)
    (hm : MarkReal ℱ J) (hv : Integrable (bracket ρ J) (roll Q a 0 T)) (n : ℕ) :
    Integrable (impulse ρ (boxFee n J)) (roll Q a 0 T) := by
  refine ((box_price C₀ ha hf n).add hv).mono'
    ((mark_rate C₀.meas).mul (boxFee_mark hm n)).meas.aestronglyMeasurable ?_
  filter_upwards with q
  rw [Real.norm_eq_abs,impulse,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  change _ ≤ (ρ q).toReal * oneBox Ω n q + (ρ q).toReal * (J q)^2
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases h : q ∈ inBand Ω n
  · simp only [oneBox,boxFee,indicator_of_mem h]
    nlinarith [sq_nonneg (|J q|-1),sq_abs (J q)]
  simp [oneBox,boxFee,h,sq_nonneg]

theorem boxed_sum [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (ha : a ∈ Ioo (1:ℝ) 2) (hf : ∀ q, ρ q ≠ ∞)
    (hm : MarkReal ℱ J) (hv : Integrable (bracket ρ J) (roll Q a 0 T)) (n : ℕ) :
    TerminalIntegral Q N T ρ (compensatedSum N T ρ (boxFee n J)) (boxFee n J) :=
  signed_mark_integral C₀ hf (boxFee_mark hm n) (box_cost C₀ ha hf hm hv n) (box_bracket hv n)

lemma box_approximation (hv : Integrable (bracket ρ J) (roll Q a 0 T)) :
    JumpLimit (roll Q a 0 T) ρ (fun n => boxFee n J) J := by
  apply JumpLimit.cut hv
  · filter_upwards [roll_window Q a T] with q hq
    filter_upwards [hq] with n hn
    exact indicator_of_mem (show q ∈ inBand Ω n from hn) _
  intro n
  filter_upwards with q
  by_cases h : q ∈ inBand Ω n <;> simp [boxFee,h]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.box_bracket
#print axioms StableHeat.Growth.Sampling.Quadratic.box_cost
#print axioms StableHeat.Growth.Sampling.Quadratic.boxed_sum
#print axioms StableHeat.Growth.Sampling.Quadratic.box_approximation

