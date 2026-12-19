import checks.MeanLimit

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

theorem process_limit [IsFiniteMeasure Q] (C₀ : Balance N Q T ρ)
    (hx : ∀ n, Process Q N T ρ (V n) (V₀ n) 0 (fees n))
    (hh : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, agrees T (V n) X w)
    (hb : uniformOn Q T B V) (ht : Trace Q ℱ T X X₀) (hj : Changes Q N T X X₀ J)
    (he : ∀ᵐ q ∂roll Q a 0 T, ∀ᶠ n in atTop, fees n q = J q)
    (hl : ∀ n, ∀ᵐ q ∂roll Q a 0 T, fees n q = 0 ∨ fees n q = J q) :
    Process Q N T ρ X X₀ 0 J := by
  have hi := bound_sequence C₀ hx hb hj.mark he
  refine ⟨ht,hj,zero_limit hx hh hb,hi,?_⟩
  have hs (n) : Mean Q ℱ a T (mainSquare (V n)) (bracket ρ (fees n)) := by
    rw [← second_zero ρ (V₀ n)]
    exact (hx n).square
  rw [second_zero]
  apply mean_limit (fun n => (hx n).trace.square) hs _ (B := B^2) _ hi
  · filter_upwards [he] with q hq
    filter_upwards [hq] with n hn
    simp only [bracket,impulse,hn]
  · intro n
    filter_upwards [hl n] with q hq
    rcases hq with h | h <;> simp [bracket,impulse,h]
  · filter_upwards [hh] with w hw
    filter_upwards [hw] with n hn r hr
    simp only [mainSquare,hn r hr]
  · intro n
    filter_upwards [hb n] with w hw r hr
    simpa only [mainSquare,sq_abs,abs_sq] using pow_le_pow_left₀ (abs_nonneg _) (hw r hr) 2

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.process_limit

