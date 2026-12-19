import checks.MarkClipping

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

def markedSum (N : Noise a P ℱ) (T : ℝ) (J : Fee Ω) (w : Ω) :=
  ∫ p in markSpan 0 T, J (w,p) ∂N.N w

def compensatedSum (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞) (J : Fee Ω) (w : Ω) :=
  markedSum N T J w - debit a T (impulse ρ J) w

lemma FiniteTotal.end_eq (h : FiniteTotal N J T w₀) :
    markedSum N T J w₀ = collected N J T w₀ :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h.nn) h.meas.aestronglyMeasurable

lemma FiniteTotal.difference (h : FiniteTotal N J T w₀) (k : FiniteTotal N K T w₀) :
    move (mix 1 (-1) (collected N J) (collected N K)) w₀ 0 T =
      markedSum N T (mixFee 1 (-1) J K) w₀ := by
  have he : (fun p => mixFee 1 (-1) J K (w₀,p)) =
      fun p => J (w₀,p) - K (w₀,p) := by
    funext p
    simp [mixFee,sub_eq_add_neg]
  rw [markedSum,he,integral_sub h.int k.int]
  simp only [move,mix,collected_zero,←h.end_eq,←k.end_eq]
  unfold markedSum
  ring

lemma mark_abs_integrable (hi : Integrable (impulse ρ J) (roll Q a 0 T)) :
    Integrable (impulse ρ (absoluteFee J)) (roll Q a 0 T) := by
  apply hi.abs.congr
  filter_upwards with q
  rw [impulse,impulse,absoluteFee,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]

lemma two_signs [IsProbabilityMeasure P] [IsFiniteMeasure Q] (C₀ : Balance N Q T ρ)
    (h₁ : Process Q N T ρ (collected N J) (oldCollected N J) (impulse ρ J) J)
    (h₂ : Process Q N T ρ (collected N K) (oldCollected N K) (impulse ρ K) K)
    (hj : ∀ᵐ w ∂Q, FiniteTotal N J T w) (hk : ∀ᵐ w ∂Q, FiniteTotal N K T w) :
    let I := mixFee 1 (-1) J K
    MarkReal ℱ I ∧ Integrable (impulse ρ I) (roll Q a 0 T) ∧
    TerminalIntegral Q N T ρ (compensatedSum N T ρ I) I := by
  have hm := h₁.affine h₂ C₀ 1 (-1)
  have h : mixFee 1 (-1) (impulse ρ J) (impulse ρ K) = impulse ρ (mixFee 1 (-1) J K) := by
    funext q
    unfold impulse mixFee
    ring
  rw [h] at hm
  refine ⟨hm.points.mark,hm.mean.int, (hm.compensate C₀ ((mark_rate C₀.meas).mul hm.points.mark)).same ?_⟩
  filter_upwards [hj,hk] with w hw hv
  rw [net,compensatedSum,hw.difference hv]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.end_eq
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.difference
#print axioms StableHeat.Growth.Sampling.Quadratic.mark_abs_integrable
#print axioms StableHeat.Growth.Sampling.Quadratic.two_signs

