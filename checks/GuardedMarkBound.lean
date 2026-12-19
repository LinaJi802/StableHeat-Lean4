import checks.MarkSumGuard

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

lemma collected_zero (N : Noise a P ℱ) (J : Fee Ω) (w : Ω) :
    collected N J 0 w = 0 := by
  simp [collected, receipts, tally, markSpan]

lemma FiniteTotal.sumGuard_bound (hK : FiniteTotal N K T w₀) (hs : SimpleMarks (N.N w₀))
    (hm : MarkReal ℱ K) (hT : 0 ≤ T) (hJ : FiniteTotal N J T w₀)
    (hd : ∀ q, J q ≤ K q) (hb : ∀ q, J q ≤ n) :
    collected N J (sumGuard N T K n w₀) w₀ ≤ n + (n:ℝ) := by
  let t := sumGuard N T K n w₀
  have ht : t ∈ Icc 0 T := (sumGuard_cut hT hm n).range w₀
  rcases ht.1.eq_or_lt with h|h
  · change collected N J t w₀ ≤ _
    rw [←h,collected_zero]
    positivity
  refine (hJ.last_mark hs ⟨h,ht.2⟩ (Nat.cast_nonneg n) hb).trans (add_le_add ?_ le_rfl)
  apply le_of_tendsto (hJ.left ht.2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds h),self_mem_nhdsWithin] with u hu hv
  have hd' : u < T := lt_of_lt_of_le hv ht.2
  refine (hK.mono_read hd hd'.le).trans ?_
  exact neg_le_neg_iff.mp (guard_lower (X := fun s w => -collected N K s w)
    (w₀ := w₀) (δ := -(n:ℝ)) hu hv (hK.right hd'.le).neg hd')

theorem guarded_count [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞) (hm : MarkReal ℱ K)
    (hk : ∀ᵐ w ∂Q, FiniteTotal N K T w) (hj : MarkReal ℱ J)
    (hn : ∀ q, 0 ≤ J q) (hd : ∀ q, J q ≤ K q) (hb : ∀ q, J q ≤ n) :
    let J' := paidUntil (sumGuard N T K n) J
    Process Q N T ρ (collected N J') (oldCollected N J') (impulse ρ J') J' := by
  have ht := hk.mono fun _ h => h.smaller hj hn hd
  refine counted_cut C₀ hf hj hn ht (sumGuard_cut C₀.time hm n) (B := n+(n:ℝ)) ?_
  filter_upwards [hk,C₀.ac.ae_le N.simple_marks,ht] with w hw hs hu
  exact hw.sumGuard_bound hs hm C₀.time hu hd hb

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.collected_zero
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.sumGuard_bound
#print axioms StableHeat.Growth.Sampling.Quadratic.guarded_count

