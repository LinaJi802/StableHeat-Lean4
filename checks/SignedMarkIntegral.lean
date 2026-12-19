import checks.FiniteClipIntegral
import checks.DebitConvergence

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

lemma clip_read (hT : 0 ≤ T) (hk : FiniteTotal N (absoluteFee J) T w₀)
    (hm : ∀ n, MarkReal ℱ (markedClip N T J n)) :
    Tendsto (fun n => markedSum N T (markedClip N T J n) w₀) atTop
      (𝓝 (markedSum N T J w₀)) := by
  refine tendsto_integral_of_dominated_convergence (fun p => |J (w₀,p)|)
    (fun n => ((hm n).meas.comp (measurable_prodMk_left (x := w₀))).aestronglyMeasurable)
    hk.int ?_ ?_
  · intro n
    filter_upwards with p
    simp only [Real.norm_eq_abs,markedClip_eq]
    split
    · exact le_rfl
    rw [abs_zero]
    exact abs_nonneg _
  filter_upwards [ae_restrict_mem (markSpan_meas 0 T)] with p hp
  exact tendsto_const_nhds.congr' ((clip_full hT hk (p := p) hp.2).mono fun _ h => h.symm)

/-- Identification with the point measure minus its compensator when the two
integrals exist separately. No deterministic bound on the jump count is used. -/
theorem signed_mark_integral [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞) (hm : MarkReal ℱ J)
    (hi : Integrable (impulse ρ J) (roll Q a 0 T))
    (hv : Integrable (bracket ρ J) (roll Q a 0 T)) :
    TerminalIntegral Q N T ρ (compensatedSum N T ρ J) J := by
  have hk := finite_receipts C₀ hf (absFee_mark hm) (fun _ => abs_nonneg _)
    (mark_abs_integrable hi)
  have hc := clipped_sum C₀ hf hm hk
  have he : ∀ᵐ q ∂roll Q a 0 T, ∀ᶠ n in atTop, markedClip N T J n q = J q := by
    filter_upwards [roll_event hk a 0 T,roll_time Q a 0 T] with q hw ht
    exact clip_full C₀.time hw (p := q.2) ht.2
  refine TerminalIntegral.limit C₀ (JumpLimit.cut hv he ?_) ?_ (fun n => (hc n).2.2)
  · intro n
    filter_upwards with q
    rw [markedClip_eq]
    split <;> simp
  have hu : ∀ᵐ w ∂Q, Tendsto (fun n => debit a T (impulse ρ (markedClip N T J n)) w)
      atTop (𝓝 (debit a T (impulse ρ J) w)) := by
    refine debit_converges (fun n => (hc n).2.1) hi.abs ?_ ?_
    · intro n
      filter_upwards with q
      simp only [impulse,markedClip_eq]
      split <;> simp
      positivity
    filter_upwards [he] with q hq
    filter_upwards [hq] with n hn
    rw [impulse,impulse,hn]
  filter_upwards [hu,hk] with w hw hh
  exact (clip_read C₀.time hh (fun n => (hc n).1)).sub hw

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.clip_read
#print axioms StableHeat.Growth.Sampling.Quadratic.signed_mark_integral

