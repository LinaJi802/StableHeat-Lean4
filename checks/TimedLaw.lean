import checks.TimedRates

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

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable {k : ℝ} {Z Z' : Ω → ℝ → ℝ}


def accumulated (c : ℝ) (R : Ω × ℝ → ℝ) (s : ℝ) (w : Ω) := c + built R s w

lemma Timed.law [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : Timed ℱ R) (ha : a ∈ Ioo (1:ℝ) 2) (C₀ : Balance N Q T ρ) (hc : Cutoff ℱ T τ)
    (hi : ∀ᵐ w ∂Q, IntegrableOn (fun r => R (w,r)) (Ioc (0:ℝ) T) ∧
      (∫ r in Ioc (0:ℝ) T, |R (w,r)|) ≤ B) (c : ℝ) :
    StoppedLaw Q N T ρ τ (accumulated c R) (accumulated c R) (allocate R) 0 := by
  have hm : MarkReal ℱ (allocate R) :=
    allocate_mark (X₀ := fun t w => R (w,t)) h
  have hb := built_process N ρ hc.time hm (allocate_int ha (h.int hi))
    ⟨B,by rw [pace_allocate ha]; exact hi.mono fun _ hw => hw.2⟩
  rw [pace_allocate ha] at hb
  have hx := (constant Q N T ρ c).affine hb C₀ 1 1
  have h₁ (D : Fee Ω) : mixFee 1 1 0 D = D := by funext q; simp [mixFee]
  have h₂ : mix 1 1 (flat c) (built R) = accumulated c R := by
    funext t w; simp [mix,flat,accumulated]
  rw [h₁,h₁,h₂] at hx
  exact hx.local_law hc (ae_of_all _ fun _ _ _ _ => rfl)
    (ae_of_all _ fun _ _ => by simp [impulse])

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Timed.law

