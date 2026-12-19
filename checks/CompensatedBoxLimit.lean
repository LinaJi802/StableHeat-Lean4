import checks.CompensatedLogBoxes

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

variable {U : Ω → ℝ}

/-- Mean square convergence for the concrete compensated point sums on
|y| ≤ n+1, 1/(n+1) ≤ ζ ≤ n+1, with the exact squared error at each n. -/
theorem TerminalIntegral.square_boxes [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : TerminalIntegral Q N T ρ U J)
    (C₀ : Balance N Q T ρ) (ha : a ∈ Ioo (1:ℝ) 2) (hf : ∀ q, ρ q ≠ ∞) (hm : MarkReal ℱ J) :
    let Uₙ := fun n => compensatedSum N T ρ (boxFee n J)
    (∀ n, PairNorm Q (roll Q a 0 T) ρ (Uₙ n) (boxFee n J) U J) ∧
    Tendsto (fun n => ∫ w, (Uₙ n w - U w)^2 ∂Q) atTop (𝓝 0) := by
  have ht n := (boxed_sum C₀ ha hf hm h.energy n).dist (h.test C₀)
  refine ⟨ht,?_⟩
  have he := ((box_approximation h.energy).distance h.energy (fun n => (ht n).energy)).2
  simp only [sub_self,bracket,impulse,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,integral_zero] at he
  exact he.congr' (.of_forall fun n => (ht n).norm.symm)

lemma boxFee_int (hi : Integrable D (roll Q a 0 T)) (n : ℕ) :
    Integrable (boxFee n D) (roll Q a 0 T) :=
  hi.indicator (inBand_meas Ω n)

omit m in
lemma box_diff_dom (D : Fee Ω) (n : ℕ) (q : Ω × Mark) :
    |boxFee n D q - D q| ≤ |D q| := by
  by_cases h : q ∈ inBand Ω n <;> simp [boxFee,h]

lemma box_drift_pointwise [SFinite Q] (hi : Integrable D (roll Q a 0 T)) :
    ∀ᵐ w ∂Q, Tendsto (fun n => debit a T (boxFee n D) w) atTop
      (𝓝 (debit a T D w)) := by
  refine debit_converges (boxFee_int hi) hi.abs (fun n => ae_of_all _ (box_diff_dom D n)) ?_
  filter_upwards [roll_window Q a T] with q hq
  filter_upwards [hq] with n hn
  exact indicator_of_mem (show q ∈ inBand Ω n from hn) _

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.TerminalIntegral.square_boxes
#print axioms StableHeat.Growth.Sampling.Quadratic.boxFee_int
#print axioms StableHeat.Growth.Sampling.Quadratic.box_diff_dom
#print axioms StableHeat.Growth.Sampling.Quadratic.box_drift_pointwise

