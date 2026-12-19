import checks.CompensatedEnd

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

variable {Jₙ : ℕ → Fee Ω}

lemma JumpLimit.cut (hi : Integrable (bracket ρ J) (roll Q a 0 T))
    (he : ∀ᵐ q ∂roll Q a 0 T, ∀ᶠ n in atTop, Jₙ n q = J q)
    (hb : ∀ n, ∀ᵐ q ∂roll Q a 0 T, Jₙ n q = 0 ∨ Jₙ n q = J q) :
    JumpLimit (roll Q a 0 T) ρ Jₙ J := by
  refine ⟨hi,⟨_,hi,fun n => ?_⟩,?_⟩
  · filter_upwards [hb n] with q hh
    rcases hh with h|h
    · rw [bracket,impulse,h,zero_pow (by decide),mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    simp only [bracket,impulse,h,le_refl]
  filter_upwards [he] with q hq
  exact Or.inr (tendsto_const_nhds.congr' (hq.mono fun _ h => h.symm))

/-- Itô isometry at a fixed horizon with arbitrary integrable predictable drift. -/
theorem Process.compensate [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : Process Q N T ρ X X₀ D J) (C₀ : Balance N Q T ρ) (hd : MarkReal ℱ D) :
    TerminalIntegral Q N T ρ (net a T X D) J := by
  let _ := N.usual
  have hc := variation_cut C₀.time (earlier_pace hd a)
  have he := variation_end C₀.time (pace_fubini h.mean.int).2.1
  apply TerminalIntegral.limit C₀ _ _ (fun n => h.local_net C₀ hd (hc n))
  · apply JumpLimit.cut h.energy
    · filter_upwards [roll_event he a 0 T,roll_time Q a 0 T] with q hq ht
      filter_upwards [hq] with n hn
      simp only [paidUntil,hn,ite_eq_left ht.2]
    intro n
    filter_upwards with q
    unfold paidUntil
    split <;> simp
  filter_upwards [he] with w hw
  apply tendsto_const_nhds.congr'
  filter_upwards [hw] with n hn
  rw [hn]
  rfl

theorem Process.isometry [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : Process Q N T ρ X X₀ D J) (C₀ : Balance N Q T ρ) (hd : MarkReal ℱ D) :
    IsometryAt Q (net a T X D) (debit a T (bracket ρ J)) :=
  (h.compensate C₀ hd).isometry C₀

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.JumpLimit.cut
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.compensate
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.isometry

