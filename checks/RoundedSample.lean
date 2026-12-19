import checks.CutoffGate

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

def seenAt (X : Track Ω) (r : ℝ) (w : Ω) (s : ℝ) :=
  if s ≤ r then X s w else 0

include hx in
lemma Trace.seen (hs : s ∈ Icc (0:ℝ) T) (r : ℝ) :
    Measurable[ℱ r] (fun w => seenAt X r w s) := by
  by_cases h : s ≤ r
  · simp only [seenAt,ite_eq_left h]
    exact (hx.read _ hs).mono (ℱ.mono h) le_rfl
  · simp only [seenAt,ite_eq_right h]; exact measurable_const

include hc hx in
lemma rounded_seen (r : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (n) :
    Measurable[ℱ r] (fun w => seenAt X r w (upperTime n s t (τ w))) := by
  induction n generalizing s t with
  | zero =>
    by_cases hr : s ≤ r
    · simp only [upperTime,apply_ite (seenAt X r _)]
      exact Measurable.ite (ℱ.mono hr _ (hc.le s))
        (hx.seen ⟨hs,hst.trans ht⟩ r) (hx.seen ⟨hs.trans hst,ht⟩ r)
    · have hh (w : Ω) : ¬ upperTime 0 s t (τ w) ≤ r :=
        fun h => hr ((upper_mem 0 hst _).1.trans h)
      simp only [seenAt,ite_eq_right (hh _)]
      exact measurable_const
  | succ n ih =>
    have h₁ : s ≤ (s+t)/2 := by linarith
    have h₂ : (s+t)/2 ≤ t := by linarith
    have hp := ih hs h₁ (h₂.trans ht)
    by_cases hr : (s+t)/2 ≤ r
    · simp only [upperTime,apply_ite (seenAt X r _)]
      exact Measurable.ite (ℱ.mono hr _ (hc.le _)) hp (ih (hs.trans h₁) h₂ ht)
    · convert hp using 1
      funext w
      rw [upperTime]
      split
      · rfl
      next h =>
        have hh := (upper_mem n h₂ (τ w)).1
        rw [upper_late n h₁ (not_le.mp h)]
        exact (ite_eq_right (fun h' => hr (hh.trans h'))).trans (ite_eq_right hr).symm

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.rounded_seen

