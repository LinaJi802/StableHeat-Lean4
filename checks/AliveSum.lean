import checks.AliveBefore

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

variable (hc : Cutoff ℱ T τ) (hx : Trace Q ℱ T X X₀)

omit m in
lemma alive_sum (hst : s ≤ t) (n : ℕ) (w : Ω) (X : Track Ω)
    (τ W : Ω → ℝ) :
    aggregate W (linear (alive τ) X) n s t w =
      W w * (X (upperTime n s t (τ w)) w - X s w) := by
  unfold aggregate
  induction n generalizing s t with
  | zero =>
    by_cases h : τ w ≤ s <;> simp [split_zero,linear,alive,move,upperTime,h]
  | succ n ih =>
    have h₁ : s ≤ (s+t)/2 := by linarith
    have h₂ : (s+t)/2 ≤ t := by linarith
    rw [split_succ,ih h₁,ih h₂,upperTime]
    split
    next h => rw [upper_early n h₂ h]; ring
    next h => rw [upper_late n h₁ (not_le.mp h)]; ring

include hc hx in
lemma alive_limit (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (W : Ω → ℝ) :
    ∀ᵐ w ∂Q, Tendsto (fun n => aggregate W (linear (alive τ) X) n s t w)
      atTop (𝓝 (W w * move (held T τ X) w s t)) := by
  filter_upwards [held_eq hc hx,hx.right] with w he hw
  simp only [move,he,alive_sum hst]
  by_cases h : τ w ≤ s
  · simp only [upper_early _ hst h,min_eq_right h,min_eq_right (h.trans hst),sub_self]
    exact tendsto_const_nhds
  have h' := le_of_not_ge h
  have hl := upper_converges hst (τ w)
  rw [max_eq_right (le_min hst h')] at hl
  rw [min_eq_left h']
  exact (((hw _ ⟨hs.trans (le_min hst h'),(min_le_left _ _).trans ht⟩).comp
    (hl.mono_right (nhdsWithin_mono _ (Icc_subset_Icc le_rfl ht)))).sub_const (X s w)).const_mul _

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.alive_sum
#print axioms StableHeat.Growth.Sampling.Quadratic.alive_limit

