import checks.PassingSquareMeans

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

lemma box_bracket_limit (hi : Integrable (bracket ρ J) (roll Q a 0 T)) :
    Tendsto (fun n => ∫ q, bracket ρ (boxFee n J) q ∂roll Q a 0 T)
      atTop (𝓝 (∫ q, bracket ρ J q ∂roll Q a 0 T)) := by
  refine tendsto_integral_of_dominated_convergence (bracket ρ J)
    (fun n => (box_bracket hi n).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards with q
    have hn : 0 ≤ bracket ρ J q := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    by_cases h : q ∈ inBand Ω n
    · rw [boxFee,bracket,impulse,indicator_of_mem h]
      exact (Real.norm_of_nonneg hn).le
    simp only [boxFee,bracket,impulse,indicator_of_notMem h,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,norm_zero]
    exact hn
  filter_upwards [roll_window Q a T] with q hq
  apply tendsto_const_nhds.congr'
  filter_upwards [hq] with n hn
  rw [boxFee,bracket,impulse,bracket,impulse,indicator_of_mem (show q ∈ inBand Ω n from hn)]

variable {U : Ω → ℝ}

/-- The terminal variance is obtained by passing to the limit in the
isometries of the finite point sums. -/
theorem isometry_via_boxes [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (ha : a ∈ Ioo (1:ℝ) 2) (hf : ∀ q, ρ q ≠ ∞)
    (hm : MarkReal ℱ J) (h : TerminalIntegral Q N T ρ U J)
    (hl : Tendsto (fun n => ∫ w, (compensatedSum N T ρ (boxFee n J) w - U w)^2 ∂Q)
      atTop (𝓝 0)) :
    IsometryAt Q U (debit a T (bracket ρ J)) := by
  have hd := debit_integral h.energy
  have hV : Integrable (fun w => (U w)^2) Q := by
    have h₀ := h.dist ((constant Q N T ρ 0).free_test C₀)
    simpa [move,flat] using h₀.int
  have hb n := boxed_sum C₀ ha hf hm h.energy n
  have hI n := (hb n).isometry C₀
  have hN n := ((hb n).dist (h.test C₀)).int
  refine ⟨hV,hd.1,?_⟩
  rw [hd.2]
  apply Eq.symm
  refine square_equality (U := fun n => compensatedSum N T ρ (boxFee n J)) (V := fun _ => U)
    (fun n => (hI n).mart) (fun _ => hV) hN ?_ tendsto_const_nhds hl
  apply (box_bracket_limit h.energy).congr'
  filter_upwards with n
  exact ((hI n).equals.trans (debit_integral (hb n).energy).2).symm

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.box_bracket_limit
#print axioms StableHeat.Growth.Sampling.Quadratic.isometry_via_boxes

